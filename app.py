"""술정리 관리소 — personal liquor log (공용 배포 앱).

What lives here
  · drinks        술 한 종 = 카드 하나. owner_id = 등록한 사람(X-User). 주종·용량·도수·가격대·
                  테이스트 5축(+막걸리 탄산감) · 플레이버/안주 태그 · 재구매 판정 · 의견 ·
                  보편적 평가(public_review) · 마신 횟수 · 사진 버전.
  · drink_logs    [🥃 +1회] 를 누를 때마다 쌓이는 날짜·시각 이력.
  · photos/       DATA_DIR/photos/<id>.<webp|jpg|png> — 사진 바이너리는 JSON 에 절대 싣지 않고
                  GET api/photo/<id> 로만 내려준다(API 응답 192KB 한도 · load 응답 가볍게).
  · meta          sample_seeded — 새 DB 첫 열림에 예시 1건을 넣었는지 표시(지워도 다시 넣지 않는다).
                  migr_owner — 사람별로 나누기 전 한 목록을 방장 몫으로 1회 옮겼는지 표시.
  · app_visitors  앱을 연 사람별 한 줄(owner·member 만). 방장 화면의 `N명` 배지는 방장에게만 나간다.

술 기록은 **등록한 사람에게만** 보이고 그 사람만 고칠 수 있다. 함께 쓰기로 들어온 사람도
자기 술만 보고 자기 술만 만든다. 방장이 나만 쓰던 때 올린 행은 1회 방장 몫으로 옮긴다.

API (agent can also call these directly — e.g. after reading a bottle label in chat)
  GET  api/load                  보기 전용 링크·--shared 가 여는 응답 — 술 기록 0건 · locked · 안내.
                                 결정적 응답 — 시간·랜덤 없음. 개인 자료를 절대 담지 않는다.
  GET  api/state                 이 사람의 술 목록 + 지금 사람의 role·is_owner·can_edit
                                 (+ 방장에게만 owner_stats). viewer(헤더 없음)는 빈 목록.
  GET  api/drinks/<id>           한 술 + 음용 이력. 내 술이 아니면 404.
  POST api/drinks                새 술 등록 {name, kind, volume_ml, abv, price_band, repurchase,
                                 taste:{body,sweet,alcohol,soft,sour,fizz}, flavors, foods,
                                 opinion, public_review, photo(dataURL), count(기본 1)}
  POST api/drinks/<id>           정보 수정(보낸 항목만 바꾼다 · drink_count 도 바꾼다) — 내 술만
  POST api/drinks/<id>/drink     +1회 {note?, at?} → drink_count+1 + drink_logs 한 줄 — 내 술만
  POST api/drinks/<id>/photo     사진 넣기/바꾸기 {photo: dataURL} — 내 술만
  POST api/drinks/<id>/delete    숨기기(되돌리기 가능) — 내 술만
  POST api/drinks/<id>/restore   되돌리기 — 내 술만
  GET  api/photo/<id>            사진 바이너리 — 내 술의 사진만
  GET  api/bundle                설치 파일(.zip) — 페이지·서버 코드·원본 상자(bundle_source.py)

신원은 페이지가 붙여 주는 X-User · X-User-Role 두 헤더로만 정한다.
헤더가 없으면 viewer 이고, 기록을 바꾸는 요청은 403, 남의 술을 보거나 건드리는 요청은 404 다.

새로 설치한 빈 DB(drinks 행 0, 삭제 포함)에서 처음 연 사람(owner·member)에게 예시
「티처스 하이랜드 크림 (Teacher's)」 1건을 딱 한 번 넣는다. 이미 술이 있는 DB(기존 사용자)에는
넣지 않는다. 예시 id 는 소유자마다 다르되 늘 같다(sample-teachers01-<소유자 앞 8자>).
"""
import base64
import io
import json
import os
import re
import sqlite3
import time
import uuid
import zipfile
import zlib
from pathlib import Path

from flask import Flask, Response, jsonify, request

app = Flask(__name__)
try:  # 한글을 그대로·공백 없이 (응답 192KB 한도 보호)
    app.json.ensure_ascii = False
    app.json.compact = True
    app.json.sort_keys = False
except Exception:  # noqa: BLE001
    pass
app.config["JSON_AS_ASCII"] = False

DATA_DIR = os.environ.get("DATA_DIR", ".")
DB_PATH = os.path.join(DATA_DIR, "alcohol.db")
PHOTO_DIR = os.path.join(DATA_DIR, "photos")

APP_VERSION = "2026.12.21-r5"

# 사람별로 나누기 전의 한 목록은 방장(박영규 님)의 것이다. 술정리 관리소에서 방장의 X-User 로
# 확인된 값(api/state my_user_id · app_visitors owner 행)이다. X-User 는 앱마다 따로 발급된다.
LEGACY_OWNER_ID = "57809bfd-401e-4edb-a201-d0d065a9e3df"
LOCKED_NOTE = "술 기록은 등록한 사람의 화면에서만 보여요."

# ---------------------------------------------------------------- 어휘
KINDS = ("막걸리", "전통주·약주", "증류소주", "위스키", "와인", "사케", "맥주", "유사맥주", "기타")
ABV_BANDS = ("5%↓", "6~10", "12~17", "20~25", "30%대", "40%+")
# 2026-12-18 사용자 추가 지시: "가격 만원대 5만원대로도 입력 가능하게"
PRICE_BANDS = (
    "1만 미만", "1만원대", "2만원대", "3만원대",
    "4만원대", "5만원대", "6~9만원대", "10만원 이상",
)
PRICE_ALIASES = {
    "1만↓": "1만 미만", "1만미만": "1만 미만",
    "2만": "2만원대", "3만": "3만원대", "4만": "4만원대", "5만": "5만원대",
    "6~9만": "6~9만원대", "10만+": "10만원 이상", "10만↑": "10만원 이상",
}
REPURCHASES = ("again", "soso", "never")
REPURCHASE_ALIASES = {
    "again": "again", "soso": "soso", "so-so": "soso", "never": "never",
    "👍 또 마실래요": "again", "또 마실래요": "again", "또마실래요": "again",
    "😐 보통": "soso", "보통": "soso",
    "🚫 다신 안 마셔요": "never", "다신 안 마셔요": "never", "다신안마셔요": "never",
}
FLAVORS = ("과일", "꽃", "곡물", "누룩", "바닐라", "오크", "스모키", "깔끔")
FOODS = ("회", "전", "육류", "치즈", "가벼운 안주")
TASTES = ("body", "sweet", "alcohol", "soft", "sour", "fizz")
TASTE_LABEL = {
    "body": "바디감", "sweet": "단맛", "alcohol": "알코올감",
    "soft": "부드러움", "sour": "신맛", "fizz": "탄산감",
}

MAX_PHOTO_BYTES = 130000      # 압축된 사진(480px WebP/JPEG) 기준. base64 로는 ~173KB — 192KB 한도 안.
MAX_PHOTO_DATA_URL = 175000
MAX_NAME = 60
MAX_OPINION = 400
MAX_PUBLIC_REVIEW = 800
MAX_VOLUME = 5000
LOG_KEEP_IN_LOAD = 30         # load 응답에는 술마다 최근 30회 이력만
MAX_TIME_MS = 4102444800000   # 2100-01-01

# ---------------------------------------------------------------- 첫 설치 예시
# 새로 설치한 빈 DB 첫 열림에만 넣는 예시 1건. 개인 감상·개인 사진은 넣지 않는다.
# 시드 뒤 meta.sample_seeded = '1' 을 남겨, 사용자가 지워도 다시 생기지 않게 한다.
SAMPLE_SEED_KEY = "sample_seeded"
SAMPLE_DRINK_ID = "sample-teachers01"   # 소유자별 id 는 sample_drink_id() 가 뒤에 꼬리를 붙인다
SAMPLE_AT = 1797778800000     # 2026-12-21 00:00 KST — 늘 같은 값이라 api/load 가 결정적이다
SAMPLE_DRINK = {
    "name": "티처스 하이랜드 크림 (Teacher's)",
    "kind": "위스키",
    "volume_ml": 700,
    "abv": "40%+",
    "price_band": "1만원대",
    "repurchase": "again",
    "taste": {"body": 3, "sweet": 3, "alcohol": 3, "soft": 3, "sour": 2, "fizz": 0},
    "flavors": ["스모키", "오크", "곡물"],
    "foods": ["치즈", "육류"],
    "opinion": "(예시) 1만 원대 행사 때 가성비로 마시기 좋은 스모키 위스키. 하이볼용으로 무난.",
    "public_review": "스코틀랜드 블렌디드 위스키(700ml·40%, 피트 훈연 아드모어 몰트 중심·몰트 비중 약 45%). 평소 13,900원 안팎, 특가 시 9,900~1만 원 초반대. 높은 몰트 함량 덕분에 은은한 피트 스모키와 바닐라·꿀 단맛이 살아 있어 '1만 원대 스모키 하이볼 최강자'로 꼽히며, 니트는 다소 거칠 수 있으나 하이볼·데일리 위스키로 호평이 많음. 어울리는 안주: 견과류·훈제 안주·치즈.",
    "drink_count": 1,
}


class BadInput(ValueError):
    """잘못된 입력 — route 에서 400 으로 돌려준다."""


def now_ms():
    return int(time.time() * 1000)


def clean_str(value, limit):
    if value is None:
        return ""
    s = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", str(value)).strip()
    return s[:limit]


def clean_int(value, lo, hi, default=0):
    try:
        n = int(value)
    except (TypeError, ValueError):
        return default
    return max(lo, min(hi, n))


def clean_choice(value, allowed, alias, label_ko):
    s = clean_str(value, 30)
    if s == "":
        return ""
    s = alias.get(s, s)
    if s not in allowed:
        raise BadInput("%s 값이 올바르지 않아요. 다음 중 하나로 주세요: %s" % (label_ko, ", ".join(allowed)))
    return s


def parse_kind(value):
    return clean_choice(value, KINDS, {}, "주종")


def parse_abv(value):
    s = clean_str(value, 12).replace(" ", "")
    if s == "":
        return ""
    if s not in ABV_BANDS:
        raise BadInput("도수 구간 값이 올바르지 않아요. 다음 중 하나로 주세요: %s" % ", ".join(ABV_BANDS))
    return s


def parse_price(value):
    return clean_choice(value, PRICE_BANDS, PRICE_ALIASES, "가격대")


def parse_repurchase(value):
    return clean_choice(value, REPURCHASES, REPURCHASE_ALIASES, "재구매 판정")


def clean_list(value, allowed):
    if not isinstance(value, list):
        return []
    out = []
    for raw in value[:20]:
        s = clean_str(raw, 20)
        if s in allowed and s not in out:
            out.append(s)
    return out


def clean_taste(value, base=None):
    out = {k: int((base or {}).get(k, 0) or 0) for k in TASTES}
    if isinstance(value, dict):
        for k in TASTES:
            if k in value:
                out[k] = clean_int(value.get(k), 0, 5, out[k])
    return out


def parse_create_fields(body):
    return {
        "name": clean_str(body.get("name"), MAX_NAME),
        "kind": parse_kind(body.get("kind")),
        "volume_ml": clean_int(body.get("volume_ml"), 0, MAX_VOLUME, 0),
        "abv": parse_abv(body.get("abv")),
        "price_band": parse_price(body.get("price_band")),
        "repurchase": parse_repurchase(body.get("repurchase")),
        "opinion": clean_str(body.get("opinion"), MAX_OPINION),
        "public_review": clean_str(body.get("public_review"), MAX_PUBLIC_REVIEW),
        "flavors": clean_list(body.get("flavors"), FLAVORS),
        "foods": clean_list(body.get("foods"), FOODS),
        "taste": clean_taste(body.get("taste")),
    }


def parse_update_fields(body, row):
    """보낸 항목만 골라 (컬럼 목록, 값 목록) 으로 돌려준다."""
    sets, params = [], []
    if "name" in body:
        sets.append("name = ?")
        params.append(clean_str(body.get("name"), MAX_NAME))
    if "kind" in body:
        sets.append("kind = ?")
        params.append(parse_kind(body.get("kind")))
    if "volume_ml" in body:
        sets.append("volume_ml = ?")
        params.append(clean_int(body.get("volume_ml"), 0, MAX_VOLUME, row["volume_ml"]))
    if "abv" in body:
        sets.append("abv = ?")
        params.append(parse_abv(body.get("abv")))
    if "price_band" in body:
        sets.append("price_band = ?")
        params.append(parse_price(body.get("price_band")))
    if "repurchase" in body:
        sets.append("repurchase = ?")
        params.append(parse_repurchase(body.get("repurchase")))
    if "opinion" in body:
        sets.append("opinion = ?")
        params.append(clean_str(body.get("opinion"), MAX_OPINION))
    if "public_review" in body:
        sets.append("public_review = ?")
        params.append(clean_str(body.get("public_review"), MAX_PUBLIC_REVIEW))
    if "flavors" in body:
        sets.append("flavors = ?")
        params.append(json.dumps(clean_list(body.get("flavors"), FLAVORS), ensure_ascii=False))
    if "foods" in body:
        sets.append("foods = ?")
        params.append(json.dumps(clean_list(body.get("foods"), FOODS), ensure_ascii=False))
    if "taste" in body and isinstance(body.get("taste"), dict):
        base = {k: row["taste_" + k] for k in TASTES}
        merged = clean_taste(body.get("taste"), base)
        for k in TASTES:
            if k in body["taste"]:
                sets.append("taste_%s = ?" % k)
                params.append(merged[k])
    return sets, params


# ---------------------------------------------------------------- database

SCHEMA_DRINKS = """
CREATE TABLE IF NOT EXISTS drinks (
    id TEXT PRIMARY KEY,
    owner_id TEXT NOT NULL DEFAULT '',
    name TEXT NOT NULL DEFAULT '',
    kind TEXT NOT NULL DEFAULT '',
    volume_ml INTEGER NOT NULL DEFAULT 0,
    abv TEXT NOT NULL DEFAULT '',
    price_band TEXT NOT NULL DEFAULT '',
    repurchase TEXT NOT NULL DEFAULT '',
    taste_body INTEGER NOT NULL DEFAULT 0,
    taste_sweet INTEGER NOT NULL DEFAULT 0,
    taste_alcohol INTEGER NOT NULL DEFAULT 0,
    taste_soft INTEGER NOT NULL DEFAULT 0,
    taste_sour INTEGER NOT NULL DEFAULT 0,
    taste_fizz INTEGER NOT NULL DEFAULT 0,
    flavors TEXT NOT NULL DEFAULT '[]',
    foods TEXT NOT NULL DEFAULT '[]',
    opinion TEXT NOT NULL DEFAULT '',
    public_review TEXT NOT NULL DEFAULT '',
    drink_count INTEGER NOT NULL DEFAULT 0,
    last_drink_at INTEGER NOT NULL DEFAULT 0,
    photo_ver INTEGER NOT NULL DEFAULT 0,
    created_at INTEGER NOT NULL,
    updated_at INTEGER NOT NULL,
    deleted_at INTEGER NOT NULL DEFAULT 0
)
"""

SCHEMA_LOGS = """
CREATE TABLE IF NOT EXISTS drink_logs (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    drink_id TEXT NOT NULL,
    drank_at INTEGER NOT NULL,
    note TEXT NOT NULL DEFAULT ''
)
"""

SCHEMA_META = "CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT)"

SCHEMA_VISITORS = """
CREATE TABLE IF NOT EXISTS app_visitors (
    user_id TEXT PRIMARY KEY,
    role TEXT NOT NULL DEFAULT '',
    first_seen REAL NOT NULL DEFAULT 0,
    last_seen REAL NOT NULL DEFAULT 0
)
"""


def ensure_columns(conn):
    """이미 있는 DB 에 빠진 컬럼을 데이터 그대로 둔 채로 더한다."""
    cols = {r[1] for r in conn.execute("PRAGMA table_info(drinks)")}
    for name, ddl in (
        ("public_review", "TEXT NOT NULL DEFAULT ''"),
        ("owner_id", "TEXT NOT NULL DEFAULT ''"),
    ):
        if name in cols:
            continue
        try:
            conn.execute("ALTER TABLE drinks ADD COLUMN %s %s" % (name, ddl))
        except sqlite3.OperationalError:
            # 두 요청이 동시에 처음 열었을 때 한쪽은 이미 더해져 있을 수 있다.
            cols2 = {r[1] for r in conn.execute("PRAGMA table_info(drinks)")}
            if name not in cols2:
                raise


def get_meta(conn, key, default=""):
    row = conn.execute("SELECT v FROM meta WHERE k = ?", (key,)).fetchone()
    return row["v"] if row else default


def set_meta(conn, key, value):
    conn.execute("INSERT INTO meta(k, v) VALUES(?, ?) "
                 "ON CONFLICT(k) DO UPDATE SET v = excluded.v", (key, str(value)))


def sample_drink_id(owner_id):
    """소유자마다 겹치지 않으면서 늘 같은 예시 id (사진 id 규칙에도 맞는 문자만)."""
    tag = re.sub(r"[^0-9a-zA-Z]", "", owner_id or "")[:8] or "guest"
    return "%s-%s" % (SAMPLE_DRINK_ID, tag)


def migrate_owner(conn):
    """한 번만: 사람별로 나누기 전의 한 목록(owner_id='')을 방장 몫으로 옮긴다.

    한 번 돌고 나면 다시 돌지 않으므로, 뒤에 다른 사람이 만든 술은 건드리지 않는다.
    """
    if get_meta(conn, "migr_owner") == "1":
        return
    conn.execute("UPDATE drinks SET owner_id = ? WHERE COALESCE(owner_id, '') = ''",
                 (LEGACY_OWNER_ID,))
    set_meta(conn, "migr_owner", "1")
    conn.commit()


def insert_sample_drink(conn, drink_id, owner_id):
    """첫 설치 예시 1건(사진 없음 · 마신 횟수 1 · 이력 1줄)을 그 사람 몫으로 넣는다."""
    s = SAMPLE_DRINK
    t = s["taste"]
    conn.execute(
        """
        INSERT INTO drinks (id, owner_id, name, kind, volume_ml, abv, price_band, repurchase,
            taste_body, taste_sweet, taste_alcohol, taste_soft, taste_sour, taste_fizz,
            flavors, foods, opinion, public_review, drink_count, last_drink_at, photo_ver,
            created_at, updated_at, deleted_at)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?, ?, 0)
        """,
        (
            drink_id, owner_id, s["name"], s["kind"], s["volume_ml"], s["abv"], s["price_band"],
            s["repurchase"], t["body"], t["sweet"], t["alcohol"], t["soft"], t["sour"], t["fizz"],
            json.dumps(s["flavors"], ensure_ascii=False),
            json.dumps(s["foods"], ensure_ascii=False),
            s["opinion"], s["public_review"], s["drink_count"], SAMPLE_AT, SAMPLE_AT, SAMPLE_AT,
        ),
    )
    conn.execute(
        "INSERT INTO drink_logs (drink_id, drank_at, note) VALUES (?, ?, '')",
        (drink_id, SAMPLE_AT),
    )


def ensure_sample_seed(conn, owner_id):
    """빈 DB(drinks 행 0 · 삭제 포함)에서 처음 연 사람에게만 예시 1건을 넣는다.

    신원(X-User)을 안 뒤에 불러야 그 사람 몫(owner_id)으로 넣을 수 있다. 이미 술이 있는
    DB(기존 사용자)에는 넣지 않고, 어느 경우든 sample_seeded='1' 을 남긴다.
    그래서 사용자가 예시를 지워도 다시 나타나지 않는다.
    """
    if not owner_id or get_meta(conn, SAMPLE_SEED_KEY) == "1":
        return
    try:
        conn.execute("BEGIN IMMEDIATE")   # 두 요청이 동시에 처음 열어도 한 번만 시드된다
    except sqlite3.OperationalError:
        pass
    try:
        if get_meta(conn, SAMPLE_SEED_KEY) == "1":
            conn.rollback()
            return
        total = conn.execute("SELECT COUNT(*) AS c FROM drinks").fetchone()["c"]
        if int(total) == 0:
            insert_sample_drink(conn, sample_drink_id(owner_id), owner_id)
        set_meta(conn, SAMPLE_SEED_KEY, "1")
        conn.commit()
    except Exception:  # noqa: BLE001
        conn.rollback()
        raise


def get_db():
    os.makedirs(DATA_DIR, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=10)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute(SCHEMA_DRINKS)
    ensure_columns(conn)
    conn.execute(SCHEMA_LOGS)
    conn.execute("CREATE INDEX IF NOT EXISTS idx_logs_drink ON drink_logs(drink_id, drank_at DESC, id DESC)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_drinks_owner ON drinks(owner_id)")
    conn.execute(SCHEMA_META)
    conn.execute(SCHEMA_VISITORS)
    conn.commit()
    migrate_owner(conn)
    return conn


# ---------------------------------------------------------------- 사용자 수 (방장만)
# 정상 호출(owner·member)이 올 때마다 사람별로 한 줄씩 남긴다. 익명(viewer)은 넣지 않는다.
def record_visitor(conn, uid, role):
    uid = (uid or "").strip()
    if not uid or role not in ("owner", "member"):
        return
    ts = time.time()
    try:
        conn.execute(
            "INSERT INTO app_visitors(user_id, role, first_seen, last_seen) VALUES(?, ?, ?, ?) "
            "ON CONFLICT(user_id) DO UPDATE SET last_seen = excluded.last_seen, "
            "role = CASE WHEN app_visitors.role = 'owner' THEN 'owner' ELSE excluded.role END",
            (uid, role, ts, ts),
        )
        conn.commit()
    except sqlite3.OperationalError:
        pass


def owner_stats(conn):
    """방장 화면에만 내려 줄 사용자 수. count = 본인 포함 서로 다른 사람 수."""
    rows = conn.execute("SELECT user_id, role FROM app_visitors").fetchall()
    members = sum(1 for r in rows if (r["role"] or "") != "owner")
    return {"count": len(rows), "total_users": len(rows), "member_users": members}


def get_caller():
    """요청한 사람. 페이지가 붙여 주는 X-User / X-User-Role 헤더로만 정한다.

    헤더가 없는 호출(보기 전용 링크, 앱 밖의 api/load)은 신원 없는 viewer 다.
    """
    user_id = clean_str(request.headers.get("X-User"), 80)
    role = (request.headers.get("X-User-Role") or "").strip().lower()
    if role not in ("owner", "member"):
        role = "viewer"
    if not user_id:
        return "", "viewer"
    return user_id, role


def is_owner(role):
    return role == "owner"


def write_denied():
    """기록을 바꾸는 요청은 앱을 함께 쓰는 사람(owner·member)만. 아니면 403 응답."""
    _uid, role = get_caller()
    if role in ("owner", "member"):
        return None
    return jsonify(ok=False, message="보기 전용이라 기록을 바꿀 수 없어요."), 403


# ---------------------------------------------------------------- photos

DATA_URL_RE = re.compile(r"^data:image/(webp|jpeg|jpg|png);base64,([A-Za-z0-9+/=\s]+)$")
PHOTO_ID_RE = re.compile(r"^[0-9a-zA-Z_-]{4,40}$")
PHOTO_EXTS = ("webp", "jpg", "png")


def photo_path_for(drink_id):
    for ext in PHOTO_EXTS:
        path = os.path.join(PHOTO_DIR, "%s.%s" % (drink_id, ext))
        if os.path.isfile(path):
            return path, ext
    return "", ""


def photo_url_for(row):
    path, _ext = photo_path_for(row["id"])
    if not path:
        return ""
    ver = row["photo_ver"] or int(os.path.getmtime(path) * 1000)
    return "api/photo/%s?v=%d" % (row["id"], ver)


def save_photo(drink_id, data_url):
    """data URL(WebP/JPEG/PNG) 을 DATA_DIR/photos/<id>.<ext> 로 저장한다."""
    if not isinstance(data_url, str) or len(data_url) > MAX_PHOTO_DATA_URL:
        raise BadInput("사진이 너무 커요. 더 작은 사진으로 다시 시도해 주세요.")
    m = DATA_URL_RE.match(data_url.strip())
    if not m:
        raise BadInput("사진 형식이 올바르지 않아요.")
    kind = m.group(1).lower()
    try:
        raw = base64.b64decode(m.group(2), validate=False)
    except Exception:  # noqa: BLE001
        raise BadInput("사진을 읽지 못했어요.")
    if not raw:
        raise BadInput("사진이 비어 있어요.")
    if len(raw) > MAX_PHOTO_BYTES:
        raise BadInput("사진이 너무 커요. 조금 더 작게 줄여 주세요.")
    if kind == "webp":
        if not (raw[:4] == b"RIFF" and raw[8:12] == b"WEBP"):
            raise BadInput("WebP 사진이 아니에요.")
        ext = "webp"
    elif kind in ("jpeg", "jpg"):
        if raw[:3] != b"\xff\xd8\xff":
            raise BadInput("JPEG 사진이 아니에요.")
        ext = "jpg"
    else:
        if raw[:8] != b"\x89PNG\r\n\x1a\n":
            raise BadInput("PNG 사진이 아니에요.")
        ext = "png"
    os.makedirs(PHOTO_DIR, exist_ok=True)
    for old_ext in PHOTO_EXTS:
        if old_ext != ext:
            old = os.path.join(PHOTO_DIR, "%s.%s" % (drink_id, old_ext))
            if os.path.isfile(old):
                try:
                    os.remove(old)
                except OSError:
                    pass
    target = os.path.join(PHOTO_DIR, "%s.%s" % (drink_id, ext))
    tmp = target + ".tmp"
    with open(tmp, "wb") as fh:
        fh.write(raw)
    os.replace(tmp, target)
    return ext


# ---------------------------------------------------------------- payload

def drink_dict(conn, row, with_logs=True):
    out = {
        "id": row["id"],
        "name": row["name"],
        "kind": row["kind"],
        "volume_ml": row["volume_ml"],
        "abv": row["abv"],
        "price_band": row["price_band"],
        "repurchase": row["repurchase"],
        "taste": {k: row["taste_" + k] for k in TASTES},
        "flavors": _json_list(row["flavors"]),
        "foods": _json_list(row["foods"]),
        "opinion": row["opinion"],
        "public_review": row["public_review"],
        "drink_count": row["drink_count"],
        "last_drink_at": row["last_drink_at"],
        "photo": photo_url_for(row),
        "created_at": row["created_at"],
        "updated_at": row["updated_at"],
    }
    if with_logs:
        logs = conn.execute(
            "SELECT drank_at, note FROM drink_logs WHERE drink_id = ? "
            "ORDER BY drank_at DESC, id DESC LIMIT ?",
            (row["id"], LOG_KEEP_IN_LOAD),
        ).fetchall()
        out["logs"] = [{"at": r["drank_at"], "note": r["note"]} for r in logs]
    return out


def _json_list(text):
    try:
        val = json.loads(text or "[]")
        return val if isinstance(val, list) else []
    except Exception:  # noqa: BLE001
        return []


def options_payload():
    return {
        "kinds": list(KINDS),
        "abv": list(ABV_BANDS),
        "price": list(PRICE_BANDS),
        "flavors": list(FLAVORS),
        "foods": list(FOODS),
        "repurchase": list(REPURCHASES),
    }


def drinks_for(conn, owner_id):
    """그 사람의 술 목록(삭제 안 된 것). owner_id 가 비면 빈 목록."""
    if not owner_id:
        return []
    rows = conn.execute(
        "SELECT * FROM drinks WHERE deleted_at = 0 AND owner_id = ? "
        "ORDER BY updated_at DESC, id ASC",
        (owner_id,),
    ).fetchall()
    return [drink_dict(conn, r) for r in rows]


def load_payload():
    """api/load — 보기 전용 링크·--shared 가 여는 응답.

    주소를 아는 누구나 받는 응답이라 개인 기록은 한 건도 담지 않는다.
    (화면은 열릴 때마다 자기 신원으로 api/state 를 불러 자기 술만 받는다)
    """
    return {
        "ok": True,
        "version": APP_VERSION,
        "drinks": [],
        "locked": True,
        "note": LOCKED_NOTE,
        "options": options_payload(),
    }


def active_row(conn, drink_id, owner_id):
    return conn.execute(
        "SELECT * FROM drinks WHERE id = ? AND deleted_at = 0 AND owner_id = ?",
        (drink_id, owner_id),
    ).fetchone()


def owned_row(conn, drink_id, owner_id):
    return conn.execute(
        "SELECT * FROM drinks WHERE id = ? AND owner_id = ?",
        (drink_id, owner_id),
    ).fetchone()


# ---------------------------------------------------------------- routes

@app.get("/api/load")
def load():
    """보기 전용 링크가 여는 응답 — 술 기록은 절대 담지 않는다."""
    return jsonify(load_payload())


@app.get("/api/state")
def state():
    """앱이 여는 응답 — 이 사람의 술 목록 + 역할, 방장에게는 사용자 수(owner_stats)."""
    conn = get_db()
    try:
        user_id, role = get_caller()
        owner = is_owner(role)
        can_edit = user_id != "" and role in ("owner", "member")
        if can_edit:
            record_visitor(conn, user_id, role)
            ensure_sample_seed(conn, user_id)
        data = {
            "ok": True,
            "version": APP_VERSION,
            "drinks": drinks_for(conn, user_id) if can_edit else [],
            "locked": not can_edit,
            "options": options_payload(),
            "role": role,
            "is_owner": owner,
            "can_edit": can_edit,
            "my_user_id": user_id,
        }
        if not can_edit:
            data["note"] = LOCKED_NOTE
        if owner:
            data["owner_stats"] = owner_stats(conn)
        return jsonify(data)
    finally:
        conn.close()


@app.get("/api/drinks/<drink_id>")
def get_drink(drink_id):
    user_id, role = get_caller()
    if not user_id or role not in ("owner", "member"):
        return jsonify(ok=False, message="그 술을 찾을 수 없어요."), 404
    conn = get_db()
    try:
        row = active_row(conn, drink_id, user_id)
        if not row:
            return jsonify(ok=False, message="그 술을 찾을 수 없어요."), 404
        return jsonify(ok=True, drink=drink_dict(conn, row))
    finally:
        conn.close()


@app.post("/api/drinks")
def create_drink():
    denied = write_denied()
    if denied:
        return denied
    user_id, _role = get_caller()
    body = request.get_json(silent=True) or {}
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청 형식이 올바르지 않아요."), 400
    now = now_ms()
    did = uuid.uuid4().hex[:12]
    conn = get_db()
    try:
        try:
            f = parse_create_fields(body)
        except BadInput as exc:
            return jsonify(ok=False, message=str(exc)), 400
        photo_ver = 0
        if body.get("photo"):
            try:
                save_photo(did, body.get("photo"))
            except BadInput as exc:
                return jsonify(ok=False, message=str(exc)), 400
            photo_ver = now
        count_raw = body.get("drink_count") if "drink_count" in body else body.get("count", 1)
        count = clean_int(count_raw, 0, 999, 1)
        at = clean_int(body.get("drank_at"), 0, MAX_TIME_MS, now) or now
        last_at = at if count > 0 else 0
        conn.execute(
            """
            INSERT INTO drinks (id, owner_id, name, kind, volume_ml, abv, price_band, repurchase,
                taste_body, taste_sweet, taste_alcohol, taste_soft, taste_sour, taste_fizz,
                flavors, foods, opinion, public_review, drink_count, last_drink_at, photo_ver,
                created_at, updated_at, deleted_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0)
            """,
            (
                did, user_id, f["name"], f["kind"], f["volume_ml"], f["abv"], f["price_band"],
                f["repurchase"], f["taste"]["body"], f["taste"]["sweet"], f["taste"]["alcohol"],
                f["taste"]["soft"], f["taste"]["sour"], f["taste"]["fizz"],
                json.dumps(f["flavors"], ensure_ascii=False),
                json.dumps(f["foods"], ensure_ascii=False),
                f["opinion"], f["public_review"], count, last_at, photo_ver, now, now,
            ),
        )
        for _ in range(min(count, 100)):
            conn.execute(
                "INSERT INTO drink_logs (drink_id, drank_at, note) VALUES (?, ?, '')",
                (did, at),
            )
        conn.commit()
        row = conn.execute("SELECT * FROM drinks WHERE id = ?", (did,)).fetchone()
        return jsonify(ok=True, id=did, drink=drink_dict(conn, row))
    finally:
        conn.close()


@app.post("/api/drinks/<drink_id>")
def update_drink(drink_id):
    denied = write_denied()
    if denied:
        return denied
    user_id, _role = get_caller()
    body = request.get_json(silent=True) or {}
    if not isinstance(body, dict):
        return jsonify(ok=False, message="요청 형식이 올바르지 않아요."), 400
    conn = get_db()
    try:
        row = active_row(conn, drink_id, user_id)
        if not row:
            return jsonify(ok=False, message="그 술을 찾을 수 없어요."), 404
        try:
            sets, params = parse_update_fields(body, row)
        except BadInput as exc:
            return jsonify(ok=False, message=str(exc)), 400
        count_changed = False
        if "drink_count" in body or "count" in body:
            raw_count = body.get("drink_count") if "drink_count" in body else body.get("count")
            try:
                new_count = int(raw_count)
            except (TypeError, ValueError):
                return jsonify(ok=False, message="마신 횟수가 올바르지 않아요."), 400
            new_count = max(0, min(999, new_count))
            old_count = int(row["drink_count"] or 0)
            if new_count != old_count:
                count_changed = True
                now = now_ms()
                sets.append("drink_count = ?")
                params.append(new_count)
                if new_count == 0:
                    conn.execute("DELETE FROM drink_logs WHERE drink_id = ?", (drink_id,))
                    sets.append("last_drink_at = ?")
                    params.append(0)
                elif new_count < old_count:
                    diff = old_count - new_count
                    conn.execute(
                        "DELETE FROM drink_logs WHERE id IN ("
                        "SELECT id FROM drink_logs WHERE drink_id = ? "
                        "ORDER BY drank_at DESC, id DESC LIMIT ?)",
                        (drink_id, diff),
                    )
                    latest = conn.execute(
                        "SELECT drank_at FROM drink_logs WHERE drink_id = ? "
                        "ORDER BY drank_at DESC, id DESC LIMIT 1",
                        (drink_id,),
                    ).fetchone()
                    sets.append("last_drink_at = ?")
                    params.append(int(latest["drank_at"]) if latest else 0)
                else:
                    diff = min(new_count - old_count, 100)
                    for _ in range(diff):
                        conn.execute(
                            "INSERT INTO drink_logs (drink_id, drank_at, note) VALUES (?, ?, '')",
                            (drink_id, now),
                        )
                    sets.append("last_drink_at = ?")
                    params.append(now)
        if sets or count_changed:
            sets.append("updated_at = ?")
            params.append(now_ms())
            params.append(drink_id)
            conn.execute("UPDATE drinks SET " + ", ".join(sets) + " WHERE id = ?", params)
            conn.commit()
        row = conn.execute("SELECT * FROM drinks WHERE id = ?", (drink_id,)).fetchone()
        return jsonify(ok=True, drink=drink_dict(conn, row))
    finally:
        conn.close()


@app.post("/api/drinks/<drink_id>/drink")
def log_drink(drink_id):
    """[🥃 +1회] — 마신 횟수 +1, 음용 이력 한 줄 추가 (내 술만)."""
    denied = write_denied()
    if denied:
        return denied
    user_id, _role = get_caller()
    body = request.get_json(silent=True) or {}
    conn = get_db()
    try:
        row = active_row(conn, drink_id, user_id)
        if not row:
            return jsonify(ok=False, message="그 술을 찾을 수 없어요."), 404
        now = now_ms()
        at = clean_int(body.get("at"), 0, MAX_TIME_MS, now) or now
        note = clean_str(body.get("note"), 200)
        conn.execute(
            "UPDATE drinks SET drink_count = drink_count + 1, last_drink_at = ?, updated_at = ? "
            "WHERE id = ? AND owner_id = ?",
            (at, now, drink_id, user_id),
        )
        conn.execute(
            "INSERT INTO drink_logs (drink_id, drank_at, note) VALUES (?, ?, ?)",
            (drink_id, at, note),
        )
        conn.commit()
        row = conn.execute("SELECT * FROM drinks WHERE id = ?", (drink_id,)).fetchone()
        return jsonify(ok=True, drink=drink_dict(conn, row))
    finally:
        conn.close()


@app.post("/api/drinks/<drink_id>/photo")
def set_photo(drink_id):
    denied = write_denied()
    if denied:
        return denied
    user_id, _role = get_caller()
    body = request.get_json(silent=True) or {}
    conn = get_db()
    try:
        row = active_row(conn, drink_id, user_id)
        if not row:
            return jsonify(ok=False, message="그 술을 찾을 수 없어요."), 404
        if not body.get("photo"):
            return jsonify(ok=False, message="사진이 없어요."), 400
        try:
            save_photo(drink_id, body.get("photo"))
        except BadInput as exc:
            return jsonify(ok=False, message=str(exc)), 400
        now = now_ms()
        conn.execute(
            "UPDATE drinks SET photo_ver = ?, updated_at = ? WHERE id = ? AND owner_id = ?",
            (now, now, drink_id, user_id),
        )
        conn.commit()
        row = conn.execute("SELECT * FROM drinks WHERE id = ?", (drink_id,)).fetchone()
        return jsonify(ok=True, photo=photo_url_for(row), drink=drink_dict(conn, row))
    finally:
        conn.close()


@app.post("/api/drinks/<drink_id>/delete")
def delete_drink(drink_id):
    denied = write_denied()
    if denied:
        return denied
    user_id, _role = get_caller()
    conn = get_db()
    try:
        row = active_row(conn, drink_id, user_id)
        if not row:
            return jsonify(ok=False, message="이미 없는 술이에요."), 404
        now = now_ms()
        conn.execute(
            "UPDATE drinks SET deleted_at = ?, updated_at = ? WHERE id = ? AND owner_id = ?",
            (now, now, drink_id, user_id),
        )
        conn.commit()
        return jsonify(ok=True, id=drink_id)
    finally:
        conn.close()


@app.post("/api/drinks/<drink_id>/restore")
def restore_drink(drink_id):
    denied = write_denied()
    if denied:
        return denied
    user_id, _role = get_caller()
    conn = get_db()
    try:
        row = owned_row(conn, drink_id, user_id)
        if not row:
            return jsonify(ok=False, message="그 술을 찾을 수 없어요."), 404
        now = now_ms()
        conn.execute(
            "UPDATE drinks SET deleted_at = 0, updated_at = ? WHERE id = ? AND owner_id = ?",
            (now, drink_id, user_id),
        )
        conn.commit()
        row = conn.execute("SELECT * FROM drinks WHERE id = ?", (drink_id,)).fetchone()
        return jsonify(ok=True, drink=drink_dict(conn, row))
    finally:
        conn.close()


@app.get("/api/photo/<drink_id>")
def get_photo(drink_id):
    """사진 바이너리 — 내 술의 사진만. 남의 것이거나 viewer 면 404."""
    user_id, role = get_caller()
    if not user_id or role not in ("owner", "member"):
        return jsonify(ok=False, message="사진을 찾을 수 없어요."), 404
    if not PHOTO_ID_RE.match(drink_id or ""):
        return jsonify(ok=False, message="사진을 찾을 수 없어요."), 404
    conn = get_db()
    try:
        if not owned_row(conn, drink_id, user_id):
            return jsonify(ok=False, message="사진을 찾을 수 없어요."), 404
    finally:
        conn.close()
    path, ext = photo_path_for(drink_id)
    if not path:
        return jsonify(ok=False, message="사진이 없어요."), 404
    with open(path, "rb") as fh:
        data = fh.read()
    mime = {"webp": "image/webp", "jpg": "image/jpeg", "png": "image/png"}[ext]
    resp = Response(data, mimetype=mime)
    resp.headers["Cache-Control"] = "private, max-age=86400"
    return resp


# ---------------------------------------------------------------- 자체 빌드(.zip)
# 이 플랫폼의 백엔드 실행 쫈더에는 .py 만 들어가고 페이지(index.html)는 들어가지 않는다.
# 그래서 실행 쫈더에 원본이 있으면 그것을, 없으면 bundle_source.py 에 담아 둔 사본을 상자에 담는다.
BUNDLE_NAME = "alcohol-log.zip"
BUNDLE_PAGE = "index.html"
BUNDLE_FILES = (BUNDLE_PAGE, "app.py", "dev_app_list.py", "bundle_source.py")
BUNDLE_SKIP_DIRS = ("__pycache__", "tests", "test", "_data", "photos")
BUNDLE_SKIP_EXT = (
    ".db", ".db-wal", ".db-shm", ".sqlite", ".sqlite3", ".pyc", ".pyo", ".zip",
)

try:  # 배포본에 담아 둔 원본 사본 (없으면 실행 쫈더의 원본만 쓴다)
    import bundle_source
except Exception:  # noqa: BLE001
    bundle_source = None


def bundle_allowed(rel_path):
    for part in rel_path.replace("\\", "/").split("/"):
        if not part or part.startswith("."):
            return False
        if part in BUNDLE_SKIP_DIRS:
            return False
    return not rel_path.lower().endswith(BUNDLE_SKIP_EXT)


def bundle_files_from_disk(root):
    out = []
    for name in BUNDLE_FILES:
        path = Path(root) / name
        if path.is_file() and bundle_allowed(name):
            out.append((name, str(path)))
    return out


def bundle_bytes_from_source():
    out = {}
    if bundle_source is None:
        return out
    for name, entry in getattr(bundle_source, "FILES", {}).items():
        if not bundle_allowed(name):
            continue
        try:
            out[name] = zlib.decompress(base64.b64decode(entry["z"]))
        except Exception:  # noqa: BLE001
            continue
    return out


def bundle_zip_info(name):
    """같은 원본이면 같은 바이트가 나오도록 시각을 고정한다."""
    info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
    info.compress_type = zipfile.ZIP_DEFLATED
    return info


@app.get("/api/bundle")
def bundle():
    """설치 파일(.zip) — 페이지·서버 코드·원본 상자·README 를 그대로 담는다."""
    root = Path(__file__).resolve().parent
    buf = io.BytesIO()
    written = []
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for name, path in bundle_files_from_disk(root):
            with open(path, "rb") as fh:
                data = fh.read()
            zf.writestr(bundle_zip_info(name), data,
                        compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
            written.append(name)
        for name, data in sorted(bundle_bytes_from_source().items()):
            if name in written:
                continue
            zf.writestr(bundle_zip_info(name), data,
                        compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
            written.append(name)
    if BUNDLE_PAGE not in written or "app.py" not in written:
        return jsonify(ok=False, message="설치 파일로 담을 원본을 찾지 못했어요."), 500
    return Response(
        buf.getvalue(),
        mimetype="application/zip",
        headers={
            "Content-Disposition": "attachment; filename=%s" % BUNDLE_NAME,
            "Cache-Control": "no-store",
        },
    )


if __name__ == "__main__":
    app.run(port=8000)
