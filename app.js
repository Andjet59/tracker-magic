/* Tracker Duel Commander : import endstep, stockage (db de l'artifact) et statistiques. */
{
'use strict';
const PV = 8; // version du lecteur de replays : un replay lu par une version plus ancienne est relu
const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const safeId = s => (String(s).replace(/[^A-Za-z0-9_\-.~:@+]/g, '_').replace(/^\.+$/, '_').slice(0, 180)) || 'x';
const pc = v => v == null || !isFinite(v) ? '–' : Math.round(v * 100) + '\u00a0%';
const f1 = v => v == null || !isFinite(v) ? '–' : (Math.round(v * 10) / 10).toLocaleString('fr-FR');
const avg = a => a.length ? a.reduce((x, y) => x + y, 0) / a.length : null;
const rnd = t => t == null ? null : (t <= 0 ? 0 : Math.ceil(t / 2)); // tour global -> tour du joueur
const isW = x => x.res === 'W';
const plural = (n, s, p) => n + ' ' + (n > 1 ? (p || s + 's') : s);
const DAY = 864e5;

/* ---------- statistiques ---------- */
function wilson(k, n) { if (!n) return [0, 1]; const z = 1.96, p = k / n, d = 1 + z * z / n, c = p + z * z / (2 * n), m = z * Math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)); return [Math.max(0, (c - m) / d), Math.min(1, (c + m) / d)]; }
function erf(x) { const s = Math.sign(x); x = Math.abs(x); const t = 1 / (1 + 0.3275911 * x); const y = 1 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * Math.exp(-x * x); return s * y; }
function pval(k1, n1, k2, n2) { if (!n1 || !n2) return null; const p = (k1 + k2) / (n1 + n2), se = Math.sqrt(p * (1 - p) * (1 / n1 + 1 / n2)); if (!se) return null; const z = Math.abs(k1 / n1 - k2 / n2) / se; return 1 - erf(z / Math.SQRT2); }
const sig = p => p == null ? '' : p < 0.05 ? '<span class="sig s2" title="Différence significative (p &lt; 0,05)">●</span>' : p < 0.2 ? '<span class="sig s1" title="Tendance (p &lt; 0,2), à confirmer">○</span>' : '';
function wl(list) { let w = 0, l = 0, d = 0; for (const x of list) { if (x.res === 'W') w++; else if (x.res === 'L') l++; else if (x.res === 'D') d++; } return { w, l, d, n: w + l + d }; }
function wrBar(k, n) {
  if (!n) return '<div class="wr"><span class="mid"></span></div>';
  const [lo, hi] = wilson(k, n), p = k / n;
  return `<div class="wr" title="Intervalle de confiance à 95 % : ${pc(lo)} à ${pc(hi)}"><span class="mid"></span><i style="left:${(lo * 100).toFixed(1)}%;width:${((hi - lo) * 100).toFixed(1)}%"></i><b style="left:${(p * 100).toFixed(1)}%"></b></div>`;
}

/* ---------- état ---------- */
const S = { db: null, mb: new Map(), rp: new Map(), meta: {}, got: new Set(), f: loadF(), cs: { k: 'pw', d: -1 }, os: { k: 'n', d: -1 }, ros: [], histN: 60, histP: '*', dSrc: (() => { try { return localStorage.getItem('estk-dsrc') || ''; } catch { return ''; } })(), dList: (() => { try { return localStorage.getItem('estk-dlist') || ''; } catch { return ''; } })(), cardQ: '', cardMin: 0, noLands: true, oppDanger: false, importing: false,
  side: 'all', kType: 'nl', kCol: '', kMin: 1, kQ: '', ks: { k: 'pwv', d: -1 }, hs: { k: 'hs', d: -1 }, kAll: false, kView: (() => { try { return localStorage.getItem('estk-kv') === 'hand' ? 'hand' : 'play'; } catch { return 'play'; } })(), openCard: '', openDecks: new Set(),
  // le groupe : chaque ami enregistre ses parties sous p/<son id>/, le propriétaire du tracker à la racine
  uid: null, owner: true, pfx: '', me: '', canEdit: null, denied: false, reg: new Map(), others: new Map() };
let M = [], G = [], byMid = new Map(), DECKS = [], ALLDECKS = [], FMTS = [], hidden = new Set(), IGN = new Set(), KEEP = new Set(), QUICK = 2;
let POOL = [], PLAYERS = []; // parties de tout le groupe (une partie entre deux membres comptée une fois) ; ses joueurs
let DECKNAMES = [], DNAMES = new Map(), cmdOfName = () => null; // noms de deck endstep ; deck (commandant) -> noms endstep
let CINFO = new Map(), DECKID = new Map(); // carte -> [cmc, terrain, types, coût, couleur] ; deck -> couleurs de ses commandants
// partie sans jeu : finie en 2 tours au plus, avec 2 cartes jouées au plus (les deux joueurs confondus)
const noPlay = g => (g.turns || 0) <= 2 && ((g.land || []).length + (g.cast || []).length + (g.oppLand || []).length + (g.oppCast || []).length) <= 2;
function loadF() { try { return Object.assign({ deck: '', period: 'all', mode: 'all', fmt: '?', bots: false }, JSON.parse(localStorage.getItem('estk-f') || '{}')); } catch { return { deck: '', period: 'all', mode: 'all', fmt: '?', bots: false }; } }
function saveF() { try { localStorage.setItem('estk-f', JSON.stringify(S.f)); } catch { } }
function toast(t) { const e = $('toast'); e.textContent = t; e.classList.add('on'); clearTimeout(toast.t); toast.t = setTimeout(() => e.classList.remove('on'), 2600); }
const normRes = v => { const s = String(v ?? '').toLowerCase(); return /^(w|win|won|victory)/.test(s) ? 'W' : /^(l|loss|lost|lose|defeat)/.test(s) ? 'L' : /^(d|draw|tie)/.test(s) ? 'D' : ''; };
let RKEY = 'ratingAfter';
const rating = m => typeof m[RKEY] === 'number' ? m[RKEY] : null;
const ratingDelta = m => RKEY === 'rankedScoreAfter' ? (typeof m.rankedScoreAfter === 'number' && typeof m.rankedScoreBefore === 'number' ? m.rankedScoreAfter - m.rankedScoreBefore : null) : (typeof m.ratingDelta === 'number' ? m.ratingDelta : null);
const pts = v => { if (v == null) return '–'; const r = Math.round(v * 100); return (r > 0 ? '+' : r < 0 ? '−' : '') + Math.abs(r) + (Math.abs(r) > 1 ? '\u00a0pts' : '\u00a0pt'); };
const fmtScore = v => { try { const o = typeof v === 'string' ? JSON.parse(v) : v; if (o && typeof o === 'object') { const a = o.you ?? o.me, b = o.opponent ?? o.them ?? o.opp; if (a != null && b != null) return a + '–' + b; } } catch { } return typeof v === 'string' && v.length <= 9 ? v : ''; };
const TRACKER_URL = 'https://andjet59.github.io/tracker-magic/';
const fmtLabel = id => !id ? 'Format inconnu' : /duel/i.test(id) ? 'Duel Commander' : String(id).replace(/[-_]+/g, ' ').replace(/^\w/, c => c.toUpperCase());

const cnt = (arr, f) => { const o = new Map(); for (const x of arr) { const v = f(x); if (v) o.set(v, (o.get(v) || 0) + 1); } return [...o].sort((a, b) => b[1] - a[1]).map(x => x[0]); };
// cartes cachées : endstep envoie la main adverse (et les cartes face cachée) sous le nom « Hidden card » ; les replays lus
// avant la lecture 7 en contiennent encore, on les retire à l'affichage
const HIDDEN = /^(hidden|face[- ]?down|unknown) card$/i, hiddenCard = n => typeof n === 'string' && HIDDEN.test(n.trim());
// identité de couleur des commandants (Scryfall) : une carte hors de l'identité du commandant d'un joueur ne vient pas de
// son deck (sort volé par Commandeer, carte adverse lancée grâce à Dauthi Voidwalker, copie…) : elle n'est pas comptée pour lui.
// Les commandants inconnus sont demandés à Scryfall au chargement (ciFetch) ; en attendant, rien n'est filtré pour eux.
const CI_SEED = {"Aminatou, the Fateshifter":"BUW","Aragorn, King of Gondor":"RUW","Asmoranomardicadaistinaculdacar":"BR","Atraxa, Grand Unifier":"BGUW","Azusa, Lost but Seeking":"G","Basim Ibn Ishaq":"BU","Brigid, Clachan's Heart":"GW","Cloud, Midgar Mercenary":"W","Cultist of the Absolute":"B","Daretti, Scrap Savant":"R","Deadpool, Trading Card":"BR","Eddie Brock":"BGR","Ellie, Brick Master":"R","Ellie, Vengeful Hunter":"BR","Elminster":"UW","Emet-Selch, Unsundered":"BU","Emry, Lurker of the Loch":"U","Geist of Saint Traft":"UW","Glarb, Calamity's Augur":"BGU","Gran-Gran":"U","Gut, True Soul Zealot":"R","Ironheart, Clever Champion":"U","Jace, Multiverse Architect":"BRUW","Jennifer Walters":"GW","Karador, Ghost Chieftain":"BGW","Kefka, Court Mage":"BRU","Koma, World-Eater":"GU","Kozilek, the Great Distortion":"C","Krang, Master Mind":"U","Kraum, Ludevic's Opus":"RU","Kytheon, Hero of Akros":"W","Light-Paws, Emperor's Voice":"W","Maelstrom Wanderer":"GRU","Malcolm, Alluring Scoundrel":"U","Marath, Will of the Wild":"GRW","Mister Fantastic":"GRUW","Nashi, Searcher in the Dark":"BU","Nissa, Resurgent Animist":"G","Phelia, Exuberant Shepherd":"W","Prossh, Skyraider of Kher":"BGR","Quintorius, History Chaser":"RW","Raph & Mikey, Troublemakers":"GR","Ratchet, Field Medic":"W","Satya, Aetherflux Genius":"RUW","Sisay, Weatherlight Captain":"BGRUW","Slimefoot and Squee":"BGR","Superior Spider-Man":"BU","Tana, the Bloodsower":"GR","Terra, Magical Adept":"BGRUW","Thanos, the Mad Titan":"BGRUW","Thrasios, Triton Hero":"GU","Tiamat":"BGRUW","Tifa Lockhart":"G","Tivit, Seller of Secrets":"BUW","Tokka & Rahzar, Terrible Twos":"BR","Toph, Greatest Earthbender":"GR","Tymna the Weaver":"BW","Uro, Titan of Nature's Wrath":"GU","Vraska, Soul of Stone":"RUW","Winter, Cynical Opportunist":"BG","Yoshimaru, Ever Faithful":"W"};
const CIMAP = new Map(Object.entries(CI_SEED));
try { const o = JSON.parse(localStorage.getItem('estk-ci') || '{}'); for (const [k, v] of Object.entries(o || {})) if (typeof v === 'string' && /^[WUBRGC]{1,5}$/.test(v)) CIMAP.set(k, v); } catch { }
const ciOf = cmd => { if (!cmd) return null; let id = ''; for (const c of String(cmd).split(' + ')) { const v = CIMAP.get(c); if (v == null) return null; id += v; } return id; };
const ciMiss = new Set(); let ciBusy = false;
async function ciFetch(names) {
  const want = [...names].filter(n => n && !CIMAP.has(n) && !ciMiss.has(n) && n.length < 150).slice(0, 150);
  if (!want.length || ciBusy) return false;
  ciBusy = true; let got = false; for (const n of want) ciMiss.add(n); // une seule demande par nom et par visite
  const key = x => String(x).toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g, '').trim();
  try {
    for (let i = 0; i < want.length; i += 75) {
      const part = want.slice(i, i + 75);
      const r = await fetch('https://api.scryfall.com/cards/collection', { method: 'POST', headers: { 'Content-Type': 'application/json', Accept: 'application/json' }, body: JSON.stringify({ identifiers: part.map(x => ({ name: x.split(' // ')[0] })) }) });
      if (!r.ok) break;
      const j = await r.json(), by = new Map();
      for (const c of (j.data || [])) for (const f of [c].concat(c.card_faces || [])) if (f && f.name && !by.has(key(f.name))) by.set(key(f.name), c);
      for (const x of part) { const c = by.get(key(x)) || by.get(key(x.split(' // ')[0])); if (c && Array.isArray(c.color_identity)) { CIMAP.set(x, c.color_identity.join('') || 'C'); got = true; } }
    }
    if (got) { const o = {}; for (const [k, v] of CIMAP) if (!(k in CI_SEED)) o[k] = v; localStorage.setItem('estk-ci', JSON.stringify(o)); }
  } catch { } finally { ciBusy = false; }
  return got;
}
// couleurs du coût de mana imprimé (la couleur lue en partie peut avoir été changée par un effet) ; terrains et cartes sans coût jamais filtrés
function offIdentity(o, cmd, info) {
  const id = ciOf(cmd); if (!id || !o || !info) return o;
  let ch = false; const r = {};
  for (const [k, v] of Object.entries(o)) { const i = info[k], cs = i && typeof i[3] === 'string' ? i[3].replace(/[^WUBRG]/g, '') : ''; if ([...cs].some(c => !id.includes(c))) { ch = true; continue; } r[k] = v; }
  return ch ? r : o;
}
function cleanGame(g) {
  const strip = o => { if (!o || typeof o !== 'object' || !Object.keys(o).some(hiddenCard)) return o; const r = {}; for (const [k, v] of Object.entries(o)) if (!hiddenCard(k)) r[k] = v; return r; };
  const arr = a => Array.isArray(a) && a.some(hiddenCard) ? a.filter(n => !hiddenCard(n)) : a;
  const o = Object.assign({}, g, { cards: offIdentity(strip(g.cards), g.myCmd, g.info), oppCards: offIdentity(strip(g.oppCards), g.oppCmd, g.info), info: strip(g.info), dmg: strip(g.dmg), open: arr(g.open), oppOpen: arr(g.oppOpen) });
  if (Array.isArray(o.open) && !o.open.length) o.open = null;
  if (Array.isArray(o.oppOpen) && !o.oppOpen.length) o.oppOpen = undefined;
  return o;
}
let QN = [], QS = null, qc = null, qShow = () => {}; // recherche de carte : noms, stats en cache
const normName = x => String(x || '').toLowerCase().normalize('NFD').replace(/[̀-ͯ]/g, '').trim();

/* ---------- une carte, un seul nom ---------- */
// les deux faces d'une carte double face comptent comme une seule carte, sous le nom de sa face avant
// (ex. Volcanic Fissure -> Sundering Eruption), et les deux moitiés d'une carte scindée sous son nom complet.
// Sources : cards/index.js (faces connues d'après Scryfall), les liens notés par le lecteur de replays (alt, depuis la
// lecture 8) et les noms « A // B » des replays.
const FACE_S = new Map();
try { const f = window.ESCARDS && window.ESCARDS.faces; if (f && typeof f === 'object') for (const [b, a] of Object.entries(f)) if (typeof a === 'string' && a && a !== b) FACE_S.set(b, a); } catch { }
let CANON = new Map(), CSIG = '', ALIAS = new Map(); // autre nom -> nom retenu ; nom retenu -> ses autres noms
const canon = n => CANON.get(n) || n;
const canonCmd = s => s ? String(s).split(' + ').map(canon).join(' + ') : s;
// recalcule les noms à partir des replays de tout le groupe ; vrai si quelque chose a changé
function updateCanon(rps) {
  const m = new Map(), root = n => { for (let i = 0; i < 8 && m.has(n); i++) n = m.get(n); return n; };
  const link = (b, a) => { if (typeof b !== 'string' || typeof a !== 'string' || !b || !a || b === a || b.length > 150 || a.length > 150 || m.has(b) || hiddenCard(b) || hiddenCard(a) || root(a) === b) return; m.set(b, a); };
  for (const [b, a] of FACE_S) link(b, a);
  const split = new Set();
  for (const rp of rps) for (const r of rp.values()) for (const g of (r.games || [])) {
    if (g.alt && typeof g.alt === 'object') for (const [b, a] of Object.entries(g.alt)) link(b, a);
    for (const o of [g.info, g.cards, g.oppCards]) if (o && typeof o === 'object') for (const n of Object.keys(o)) if (n.includes(' // ')) split.add(n);
  }
  for (const n of split) {
    const [a, b] = n.split(' // ').map(s => s.trim());
    if (!a || !b) continue;
    if (root(a) === root(b)) link(n, root(a)); // double face : « avant // arrière » -> la face avant
    else { link(a, n); link(b, n); } // carte scindée ou aventure : chaque moitié -> le nom complet
  }
  const out = new Map(); for (const k of m.keys()) { const r = root(k); if (r !== k) out.set(k, r); }
  const sig = [...out].map(x => x.join('>')).sort().join('|');
  if (sig === CSIG) return false;
  CANON = out; CSIG = sig; ALIAS = new Map();
  for (const [k, v] of out) { if (!ALIAS.has(v)) ALIAS.set(v, []); ALIAS.get(v).push(k); }
  return true;
}
// une carte vue sous ses deux noms dans la même partie : première arrivée en main et premier tour joué, lancements additionnés
function mergeC(a, b) {
  const o = Object.assign({}, a);
  if (b.o) o.o = 1;
  for (const k of ['d', 'p', 'v']) if (b[k] != null && (o[k] == null || b[k] < o[k])) { o[k] = b[k]; if (k === 'v') o.s = b.s; }
  for (const k of ['c', 'k', 'x']) if (b[k]) o[k] = (o[k] || 0) + b[k];
  if (o.p != null) { delete o.v; delete o.s; }
  return o;
}
// la partie sous les noms retenus ; les noms lus dans le replay restent dans raw (l'historique les affiche)
function canonGame(g) {
  if (!CANON.size) return g;
  const has = o => !!o && typeof o === 'object' && Object.keys(o).some(n => CANON.has(n)), hasA = a => Array.isArray(a) && a.some(n => CANON.has(n));
  const mc = canonCmd(g.myCmd), oc = canonCmd(g.oppCmd);
  if (!(has(g.cards) || has(g.oppCards) || hasA(g.open) || hasA(g.oppOpen) || has(g.info) || has(g.dmg) || mc !== g.myCmd || oc !== g.oppCmd)) return g;
  const cards = o => { if (!has(o)) return o; const r = {}; for (const [n, c] of Object.entries(o)) { const k = canon(n); r[k] = r[k] ? mergeC(r[k], c || {}) : Object.assign({}, c); } return r; };
  const info = o => { if (!has(o)) return o; const r = {}; for (const [n, v] of Object.entries(o)) { const k = canon(n); if (!(k in r) || n === k) r[k] = v; } return r; };
  const sum = o => { if (!has(o)) return o; const r = {}; for (const [n, v] of Object.entries(o)) { const k = canon(n); r[k] = (r[k] || 0) + (Number(v) || 0); } return r; };
  g.raw = { cards: g.cards, oppCards: g.oppCards, open: g.open, oppOpen: g.oppOpen };
  return Object.assign(g, { cards: cards(g.cards), oppCards: cards(g.oppCards), open: hasA(g.open) ? g.open.map(canon) : g.open, oppOpen: hasA(g.oppOpen) ? g.oppOpen.map(canon) : g.oppOpen, info: info(g.info), dmg: sum(g.dmg), myCmd: mc, oppCmd: oc });
}

/* ---------- images des cartes ---------- */
// celles livrées avec le tracker (cards/index.js, d'après Scryfall) et celles que le favori ajoute à chaque synchro :
// fichiers du tracker, notés dans meta/img de chaque joueur (nom de carte -> id du fichier)
const IMG_S = new Map(); let IMG_D = new Map();
try { const c = window.ESCARDS; if (c && c.cards && typeof c.cards === 'object') for (const [n, f] of Object.entries(c.cards)) if (typeof f === 'string' && /^[a-z0-9-]{1,80}$/.test(f)) IMG_S.set(normName(n), 'cards/' + f + '.webp'); } catch { }
const ASSET_ID = /^[A-Za-z0-9][A-Za-z0-9_.-]{0,127}$/;
function imgUrl(name, al) {
  const k = normName(name); if (!k) return '';
  const u = IMG_S.get(k) || IMG_D.get(k) || (k.includes(' // ') ? imgUrl(k.split(' // ')[0], 1) : '');
  if (u || al) return u;
  // sinon l'image d'un autre nom de la même carte (l'autre face d'une carte double face)
  for (const a of ALIAS.get(name) || []) { const v = imgUrl(a, 1); if (v) return v; }
  return 'https://api.scryfall.com/cards/named?format=image&version=normal&exact=' + encodeURIComponent(String(name).split(' // ')[0]);
}
// empreinte d'un nom de carte (5 caractères) : le favori s'en sert pour ne pas renvoyer les images que le tracker a déjà
const fp = s => { s = String(s || '').toLowerCase().normalize('NFD').replace(/[̀-ͯ]/g, '').trim(); let h = 2166136261; for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619) >>> 0; } return (h % 60466176).toString(36).padStart(5, '0'); };
// vignette : l'illustration recadrée ; sans image, un carré à la couleur de la carte
// vignettes : l'image recadrée sur l'illustration, toutes livrées d'un coup par cards/thumbs.js (une seule requête)
const THB = new Map();
const thumbSrc = u => {
  const m = /^cards\/([a-z0-9-]+)\.webp$/.exec(u), T = self.ESTHUMBS; if (!m || !T || typeof T[m[1]] !== 'string') return '';
  let v = THB.get(m[1]);
  if (!v) { try { const b = atob(T[m[1]]), a = new Uint8Array(b.length); for (let i = 0; i < b.length; i++) a[i] = b.charCodeAt(i); v = URL.createObjectURL(new Blob([a], { type: 'image/webp' })); } catch { v = ''; } THB.set(m[1], v); }
  return v;
};
const thumb = (name, cls) => { const u = imgUrl(name), t = u && thumbSrc(u); return t ? `<span class="th${cls ? ' ' + cls : ''}" data-pv="${esc(name)}"><img class="tc" src="${esc(t)}" alt="" decoding="async"></span>` : u ? `<span class="th${cls ? ' ' + cls : ''}" data-pv="${esc(name)}"><img src="${esc(u)}" alt="" loading="lazy" decoding="async"></span>` : `<span class="th ph ${ccls(name)}${cls ? ' ' + cls : ''}" aria-hidden="true"></span>`; };
// un commandant, ou deux partenaires côte à côte dans la même vignette
const cmdThumb = (cmd, cls) => { const p = String(cmd || '').split(' + ').filter(Boolean); return p.length > 1 ? `<span class="thp${cls ? ' ' + cls : ''}">${p.slice(0, 2).map(x => thumb(x, cls)).join('')}</span>` : thumb(p[0] || '', cls); };
// la carte entière ; un clic ouvre sa fiche
const cardPic = (name, pv) => { const u = imgUrl(name); return u ? `<img class="ci" src="${esc(u)}" alt="${esc(name)}" loading="lazy" decoding="async" data-cardpop="${esc(name)}"${pv ? ` data-pv="${esc(name)}"` : ''}>` : ''; };
// grande image en tête d'onglet (un commandant peut avoir un partenaire)
const heroPic = name => { const p = String(name || '').split(' + ').filter(n => imgUrl(n)).slice(0, 2); return p.length ? `<div class="hero-c${p.length > 1 ? ' two' : ''}">${p.map(n => `<button type="button" class="hero-b" data-cardpop="${esc(n)}" aria-label="Fiche de la carte ${esc(n)}">${cardPic(n)}</button>`).join('')}</div>` : ''; };
// les parties d'un joueur, avec ses propres réglages (decks ignorés, matchs masqués, matchs comptés quand même)
function buildSet(mbM, rpM, meta) {
  const hid = new Set((meta.hidden && meta.hidden.ids) || []);
  const M = [];
  for (const b of mbM.values()) for (const m of Object.values(b.items || {})) if (m && m.id != null) M.push(Object.assign({}, m));
  for (const m of M) { m._t = Date.parse(m.createdAt || m.endedAt || '') || 0; m._res = normRes(m.result); m.res = m._res; m._opp = (m.opps || [])[0] || ''; m._games = []; }
  M.sort((a, b) => b._t - a._t);
  const byMid = new Map(M.map(m => [String(m.id), m]));
  const reps = [...rpM.values()].sort((a, b) => (a.src === 'bm' ? 0 : 1) - (b.src === 'bm' ? 0 : 1));
  const seen = new Set(), G = [];
  for (const r of reps) {
    const key = (r.rec || r.id) + '|' + (r.opp || '');
    if (seen.has(key)) continue; seen.add(key);
    const t = Date.parse(r.at || r.rec || '') || 0;
    let m = r.mid != null ? byMid.get(String(r.mid)) : null;
    if (!m && r.opp) m = M.find(x => x._opp === r.opp && Math.abs(x._t - t) < 3 * 3600e3) || null;
    for (const g of (r.games || [])) {
      const row = canonGame(Object.assign(cleanGame(g), { key: r.id + '#' + g.g, rid: r.id, m, mid: m ? String(m.id) : null, rmid: r.mid != null ? String(r.mid) : null, _t: t + (g.g || 1) * 1000, _t0: t, opp: r.opp || '', meName: r.me || '', bot: !!r.bot, fmt: r.fmt || (m && m.formatId) || '', stakes: (m && m.stakes) || '' }));
      G.push(row); if (m) m._games.push(row);
    }
  }
  // un deck = son commandant : plusieurs noms de deck endstep (« Emry », « Emry test »…) désignent le même deck
  const nameCmd = new Map();
  for (const g of G) if (g.m && g.m.deckName && g.myCmd) { const c = nameCmd.get(g.m.deckName) || {}; c[g.myCmd] = (c[g.myCmd] || 0) + 1; nameCmd.set(g.m.deckName, c); }
  const CMDS = [...new Set(G.map(g => g.myCmd).filter(Boolean))];
  const norm = x => String(x || '').toLowerCase().normalize('NFD').replace(/[̀-ͯ]/g, '').replace(/[^a-z0-9]+/g, ' ').trim();
  const firstWord = c => norm(String(c).split(',')[0]).split(' ').filter(t => !['the', 'a', 'an', 'le', 'la', 'les', 'l'].includes(t))[0] || '';
  const cmdOfName = name => {
    if (!name) return null;
    const o = nameCmd.get(name); if (o) return Object.entries(o).sort((a, b) => b[1] - a[1])[0][0];
    const toks = norm(name).split(' ');
    const hits = CMDS.filter(c => c.split(' + ').some(p => { const f = firstWord(p); return f.length >= 3 && toks.includes(f); }));
    return hits.length === 1 ? hits[0] : null;
  };
  for (const g of G) g.deck = g.myCmd || cmdOfName(g.m && g.m.deckName) || (g.m && g.m.deckName) || 'Deck inconnu';
  for (const m of M) { m._games.sort((a, b) => (a.g || 0) - (b.g || 0)); const mc = {}; for (const g of m._games) if (g.myCmd) mc[g.myCmd] = (mc[g.myCmd] || 0) + 1; m._deck = (Object.entries(mc).sort((a, b) => b[1] - a[1])[0] || [])[0] || cmdOfName(m.deckName) || m.deckName || 'Deck inconnu'; m._fmt = m.formatId || (m._games[0] && m._games[0].fmt) || ''; m._bot = m._games.some(g => g.bot); m._oppCmd = (m._games.find(g => g.oppCmd) || {}).oppCmd || ''; }
  G.sort((a, b) => b._t - a._t);
  const ALLDECKS = cnt([...M, ...G.filter(g => !g.m)], x => x._deck || x.deck);
  const DECKNAMES = cnt(M, m => m.deckName);
  // parties qui n'apportent rien : decks ignorés (« Untitled » par défaut) et matchs sans jeu
  const prefs = meta.prefs || {};
  const IGN = new Set(Array.isArray(prefs.ignoreDecks) ? prefs.ignoreDecks : DECKNAMES.filter(d => /^untitled\b/i.test(d)));
  const KEEP = new Set(Array.isArray(prefs.keep) ? prefs.keep : []);
  // abandon rapide : en partie normale (non classée), tu abandonnes au plus tard à ton tour QUICK (deck en test…) ; 0 = désactivé
  // réglage v2 (quickV) : avant, la limite par défaut était 4 et valait aussi en classé
  const QUICK = prefs.quickV === 2 && Number.isInteger(prefs.quick) ? prefs.quick : 2;
  const quick = g => QUICK > 0 && g.res === 'L' && g.end === 'abandon' && g.turns && rnd(g.turns) <= QUICK && ((g.m && g.m.stakes) || g.stakes) !== 'ranked';
  for (const m of M) {
    const a = Date.parse(m.createdAt || ''), b = Date.parse(m.endedAt || '');
    m._dur = a && b && b >= a ? (b - a) / 1000 : null;
    m._junk = KEEP.has('m:' + m.id) ? '' : IGN.has(m.deckName) ? 'deck' : ((m._dur != null && m._dur < 180) || (m._games.length && m._games.every(noPlay))) ? 'nogame' : (m._games.length && m._games.every(g => noPlay(g) || quick(g))) ? 'rapide' : '';
  }
  for (const g of G) {
    g._junk = g.m ? (g.m._junk || (KEEP.has('m:' + g.m.id) ? '' : noPlay(g) ? 'nogame' : quick(g) ? 'rapide' : '')) : (KEEP.has('r:' + g.rid) ? '' : noPlay(g) ? 'nogame' : quick(g) ? 'rapide' : '');
    g._out = !!(g._junk || hid.has('r:' + g.rid) || (g.mid && hid.has('m:' + g.mid))); // pas compté par ce joueur
  }
  const DECKS = cnt([...M.filter(m => !m._junk), ...G.filter(g => !g.m && !g._junk)], x => x._deck || x.deck);
  const DNAMES = new Map(); for (const m of M) if (m.deckName && !IGN.has(m.deckName)) { if (!DNAMES.has(m._deck)) DNAMES.set(m._deck, new Set()); DNAMES.get(m._deck).add(m.deckName); }
  return { M, G, byMid, hidden: hid, IGN, KEEP, QUICK, DECKS, ALLDECKS, DECKNAMES, DNAMES, cmdOfName, me: cnt(reps, r => r.me)[0] || '', rp: rpM, sync: meta.sync || null, img: (meta.img && meta.img.m) || null };
}
function rebuild() {
  // noms des cartes (faces des cartes double face) : s'ils changent, les parties des amis sont relues avec les nouveaux noms
  if (updateCanon([S.rp, ...[...S.others.values()].map(o => o.rp).filter(Boolean)])) for (const o of S.others.values()) if (o.set) o.set = buildSet(o.mb, o.rp, o.meta);
  const own = buildSet(S.mb, S.rp, S.meta);
  ({ M, G, byMid, hidden, IGN, KEEP, QUICK, DECKS, ALLDECKS, DECKNAMES, DNAMES, cmdOfName } = own);
  RKEY = M.filter(m => typeof m.rankedScoreAfter === 'number').length > M.filter(m => typeof m.ratingAfter === 'number').length ? 'rankedScoreAfter' : 'ratingAfter';
  if (own.me) S.me = own.me;
  if (S.f.deck && !DECKS.includes(S.f.deck)) { const c = cmdOfName(S.f.deck); S.f.deck = c && DECKS.includes(c) ? c : ''; }
  // les autres joueurs du groupe : le propriétaire du tracker (pour un ami) et chaque ami inscrit
  const sets = [Object.assign({ key: S.pfx || '/', mine: true }, own)];
  for (const [k, o] of S.others) if (o.set) sets.push(Object.assign({ key: k || '/', mine: false }, o.set, { me: o.set.me || ((S.reg.get(k) || {}).name) || '' }));
  FMTS = cnt(sets.flatMap(x => [...x.M, ...x.G.filter(g => !g.m)]), x => x._fmt || x.fmt);
  if (S.f.fmt === '?' && FMTS.length) S.f.fmt = FMTS.find(f => /duel/i.test(f)) || '';
  CINFO = new Map();
  for (const x of sets) for (const r of x.rp.values()) for (const g of (r.games || [])) for (const [n, v] of Object.entries(g.info || {})) { const o = CINFO.get(n); if (!hiddenCard(n) && Array.isArray(v) && (!o || (o[3] == null && v[3] != null))) CINFO.set(n, v); }
  for (const [a, c] of CANON) if (!CINFO.has(c) && CINFO.has(a)) CINFO.set(c, CINFO.get(a));
  DECKID = new Map(ALLDECKS.map(d => [d, identity([d])]));
  // images ajoutées par le favori, chez chaque joueur
  IMG_D = new Map();
  for (const x of sets) { const m = x.img; if (!m || typeof m !== 'object') continue; for (const [n, id] of Object.entries(m)) { if (typeof id !== 'string' || !ASSET_ID.test(id)) continue; const k = normName(n); if (k && !IMG_S.has(k) && !IMG_D.has(k)) IMG_D.set(k, '/_blob/' + encodeURIComponent(id)); } }
  POOL = poolGames(sets);
  // identités de couleur manquantes : demandées à Scryfall, puis tout est relu
  const cn = new Set(); for (const x of sets) for (const g of x.G) for (const c of [g.myCmd, g.oppCmd]) for (const p of String(c || '').split(' + ')) if (p && !CIMAP.has(p)) cn.add(p);
  if (cn.size && !ciBusy) ciFetch(cn).then(ok => { if (!ok) return; for (const o of S.others.values()) if (o.set) o.set = buildSet(o.mb, o.rp, o.meta); rebuild(); render(); });
  // un même joueur peut avoir deux espaces (ancien et nouveau compte) : une seule ligne par nom, parties additionnées, dernière synchro
  const pl = new Map();
  for (const x of sets) {
    const n = x.G.filter(g => !g._out).length, at = x.sync && x.sync.at, k = x.mine ? '\u0001' : normName(x.me) || x.key;
    const o = pl.get(k);
    if (!o) pl.set(k, { key: x.key, mine: x.mine, name: x.me, n, at });
    else { o.n += n; if (at && (!o.at || Date.parse(at) > Date.parse(o.at))) o.at = at; }
  }
  PLAYERS = [...pl.values()].filter(p => p.mine || p.n);
}
// la même partie vue des deux côtés : celle de deux membres du groupe qui ont joué ensemble
const flipRes = r => r === 'W' ? 'L' : r === 'L' ? 'W' : r;
function flip(g) {
  return Object.assign({}, g, {
    res: flipRes(g.res), play: g.play === 'play' ? 'draw' : g.play === 'draw' ? 'play' : g.play,
    mull: g.oppMull, oppMull: g.mull, open: g.oppOpen || null, oppOpen: g.open || undefined, openLands: null, openCmc: null,
    myCmd: g.oppCmd, oppCmd: g.myCmd, cmdCasts: g.oppCmdCasts, oppCmdCasts: g.cmdCasts,
    land: g.oppLand, oppLand: g.land, cast: g.oppCast, oppCast: g.cast, lifeMe: g.lifeOpp, lifeOpp: g.lifeMe,
    finalLife: g.finalLife ? [g.finalLife[1], g.finalLife[0]] : null, cards: g.oppCards, oppCards: g.cards, dmg: {},
    deck: g.oppCmd || 'Deck inconnu', meName: g.opp, opp: g.meName, flipped: true
  });
}
// toutes les parties du groupe, chacune une seule fois : ta version d'abord, sinon celle du premier joueur qui l'a importée.
// Une partie écartée par l'un des deux joueurs (deck ignoré, match masqué, partie sans jeu) est écartée pour tout le groupe.
function sameGame(y, g) {
  if ((y.g || 1) !== (g.g || 1) || !y._t0 || !g._t0 || Math.abs(y._t0 - g._t0) > 600e3) return false;
  const eq = (u, v) => !u || !v || u === v;
  if (normName(y.meName) === normName(g.meName)) return eq(y.myCmd, g.myCmd) && eq(y.oppCmd, g.oppCmd) && eq(y.res, g.res);
  return eq(y.myCmd, g.oppCmd) && eq(y.oppCmd, g.myCmd) && eq(y.res, flipRes(g.res));
}
function poolGames(sets) {
  const out = [], byM = new Map(), byPair = new Map(), meN = normName(S.me);
  for (const x of sets) for (const g of x.G) {
    const a = normName(g.meName), b = normName(g.opp), pk = [a, b].sort().join('|') + '#' + (g.g || 1);
    const mk = g.rmid ? g.rmid + '#' + (g.g || 1) : '';
    let dup = mk ? byM.get(mk) : null;
    if (!dup && a && b) dup = (byPair.get(pk) || []).find(y => sameGame(y, g));
    if (dup) {
      if (g._out) dup._px = true;
      // l'autre joueur a aussi importé la partie : on connaît aussi sa main
      if (a && a !== normName(dup.flipped ? dup.opp : dup.meName)) (dup._tw || (dup._tw = [])).push({ g, mine: x.mine });
      continue;
    }
    const row = x.mine ? Object.assign({}, g, { mine: true }) : meN && b === meN ? Object.assign(flip(g), { mine: true }) : Object.assign({}, g, { mine: false });
    row.up = x.key; row._px = !!g._out; row.key = x.key + '/' + g.key;
    out.push(row);
    if (mk) byM.set(mk, row);
    if (a && b) { if (!byPair.has(pk)) byPair.set(pk, []); byPair.get(pk).push(row); }
  }
  return out;
}

function inF(x, isMatch, loose, hid, anyDeck) {
  const f = S.f, hd = hid || hidden;
  if (!loose && (x._junk || (isMatch ? hd.has('m:' + x.id) : (hd.has('r:' + x.rid) || (x.mid && hd.has('m:' + x.mid)))))) return false;
  if (!anyDeck && f.deck && (isMatch ? x._deck : x.deck) !== f.deck) return false;
  if (f.period !== 'all' && x._t < Date.now() - Number(f.period) * DAY) return false;
  if (f.mode !== 'all' && (x.stakes || '') !== f.mode) return false;
  if (f.fmt && f.fmt !== '?' && (isMatch ? x._fmt : x.fmt) !== f.fmt) return false;
  if (!f.bots && (isMatch ? x._bot : x.bot)) return false;
  return true;
}
const MF = () => M.filter(m => inF(m, 1));
const GF = () => G.filter(g => inF(g, 0));
// parties du groupe : période, mode, format et bots s'appliquent ; le filtre de deck ne garde que tes parties avec ce deck
function inP(g, anyDeck) {
  const f = S.f;
  if (g._px) return false;
  if (!anyDeck && f.deck && !(g.mine && g.deck === f.deck)) return false;
  if (f.period !== 'all' && g._t < Date.now() - Number(f.period) * DAY) return false;
  if (f.mode !== 'all' && (g.stakes || '') !== f.mode) return false;
  if (f.fmt && f.fmt !== '?' && g.fmt !== f.fmt) return false;
  if (!f.bots && g.bot) return false;
  return true;
}
const PF = () => POOL.filter(g => inP(g));
const RF = () => POOL.filter(g => inP(g, 1)); // la force des commandants se calcule sur toutes les parties, quel que soit ton deck
// « tes 30 parties », « les 46 parties de Bob » ou « les 120 parties du groupe (4 joueurs) »
function grpTxt(list, N) {
  const ups = new Set(list.map(g => g.up));
  if (ups.size > 1) return `les ${plural(N, 'partie')} du groupe (${ups.size} joueurs)`;
  if (ups.size === 1 && !ups.has(S.pfx || '/')) { const p = PLAYERS.find(x => ups.has(x.key)); return `les ${plural(N, 'partie')} de ${esc((p && p.name) || 'ton ami')}`; }
  return `tes ${plural(N, 'partie')}`;
}

/* ---------- couleurs de mana ---------- */
const MNAME = { W: 'blanc', U: 'bleu', B: 'noir', R: 'rouge', G: 'vert', C: 'incolore' };
function costSyms(cost) {
  const s = String(cost || '').toUpperCase(); if (!s) return [];
  const t = s.includes('{') ? [...s.matchAll(/\{([^}]+)\}/g)].map(x => x[1]) : (s.match(/\d+|[WUBRGCXSP]/g) || []);
  return t.slice(0, 12);
}
function pip(sym) {
  const parts = String(sym).split('/').filter(p => p !== 'P');
  const cols = parts.filter(p => /^[WUBRGC]$/.test(p));
  if (cols.length === 2) return `<i class="m" style="background:linear-gradient(135deg,var(--m${cols[0]}) 50%,var(--m${cols[1]}) 50%)"></i>`;
  if (cols.length === 1) return `<i class="m ${cols[0]}">${cols[0]}</i>`;
  return `<i class="m">${esc(String(parts[0] ?? sym).slice(0, 2))}</i>`;
}
function costPips(name) {
  const i = CINFO.get(name); if (!i || !i[3]) return '';
  const syms = costSyms(i[3]); if (!syms.length) return '';
  return `<span class="mc" role="img" aria-label="Coût : ${esc(syms.join(' '))}">${syms.map(pip).join('')}</span>`;
}
function colorsOf(name) {
  const i = CINFO.get(name); if (!i || (i[3] == null && i[4] == null)) return null;
  let c = typeof i[4] === 'string' ? i[4].toUpperCase().replace(/[^WUBRG]/g, '') : '';
  if (!c && i[3]) c = costSyms(i[3]).join('').replace(/[^WUBRG]/g, '');
  return c;
}
function identity(names) {
  const set = new Set(); let known = false;
  for (const n of names) for (const part of String(n || '').split(' + ')) { const c = colorsOf(part); if (c == null) continue; known = true; for (const ch of c) set.add(ch); }
  return known ? ('WUBRG'.split('').filter(c => set.has(c)).join('') || 'C') : '';
}
const idPips = (id, big) => id ? `<span class="mc${big ? ' big' : ''}" role="img" aria-label="Couleurs : ${id.split('').map(c => MNAME[c]).join(', ')}">${id.split('').map(c => `<i class="m ${c}">${c}</i>`).join('')}</span>` : '';
const cmdPips = (n, big) => idPips(identity([n]), big);
const glue = (pipsHtml, punct) => pipsHtml ? `<span class="nw">${pipsHtml}${punct}</span>` : punct;
// garde le dernier mot d'un nom collé à ses pastilles de couleur (pas de pastilles seules à la ligne)
const tailPips = (name, pips) => { const n = String(name || ''), i = n.lastIndexOf(' '); return pips ? `${esc(n.slice(0, i + 1))}<span class="nw">${esc(n.slice(i + 1))}${pips}</span>` : esc(n); };
const shortDeck = d => String(d || '').split(' + ').map(p => p.split(',')[0].trim()).join(' + ');
const dnames = d => [...(DNAMES.get(d) || [])].map(n => `«\u00a0${esc(n)}\u00a0»`).join(', ');
const RW = { W: 'Victoire', L: 'Défaite', D: 'Nul' };
const RL = r => r === 'W' ? 'V' : r === 'L' ? 'D' : r === 'D' ? 'N' : '?';

/* ---------- graphiques ---------- */
function niceTicks(y0, y1) { const st = Math.pow(10, Math.floor(Math.log10((y1 - y0) / 4 || 1))); const s = [1, 2, 2.5, 5, 10].map(k => k * st).find(k => (y1 - y0) / k <= 5) || st * 10; const a = []; for (let v = Math.ceil(y0 / s) * s; v <= y1 + 1e-9; v += s) a.push(+v.toFixed(6)); return a; }
function chart(id, series, opt = {}) {
  const el = $(id); if (!el) return;
  const svg = el.querySelector('svg'), tip = el.querySelector('.tip');
  const xs = [...new Set(series.flatMap(s => s.pts.map(p => p[0])))].sort((a, b) => a - b);
  let geo = null;
  const draw = () => {
    const W = el.clientWidth, H = el.clientHeight; if (!W || !H) return;
    const small = W < 520, all = series.flatMap(s => s.pts);
    if (!all.length) { svg.innerHTML = ''; return; }
    const lab = opt.endLabels && W >= 360;
    const pad = { l: opt.padL || 44, r: lab ? 54 : 18, t: 14, b: 30 };
    let x0 = Math.min(...all.map(p => p[0])), x1 = Math.max(...all.map(p => p[0])); if (x0 === x1) { x0 -= 1; x1 += 1; }
    let y0 = opt.yMin ?? Math.min(...all.map(p => p[1])), y1 = opt.yMax ?? Math.max(...all.map(p => p[1]));
    if (opt.yMin == null || opt.yMax == null) { const sp = (y1 - y0) || 10; if (opt.yMin == null) y0 -= sp * 0.12; if (opt.yMax == null) y1 += sp * 0.12; }
    const ticks = opt.yTicks || niceTicks(y0, y1);
    const X = v => pad.l + (v - x0) / (x1 - x0) * (W - pad.l - pad.r), Y = v => H - pad.b - (v - y0) / (y1 - y0) * (H - pad.t - pad.b);
    let h = '';
    for (const v of ticks) h += `<line x1="${pad.l}" x2="${W - pad.r}" y1="${Y(v)}" y2="${Y(v)}" class="grid"/><text x="${pad.l - 8}" y="${Y(v) + 4}" text-anchor="end">${esc(opt.yFmt ? opt.yFmt(v) : v)}</text>`;
    if (opt.ref != null) h += `<line x1="${pad.l}" x2="${W - pad.r}" y1="${Y(opt.ref)}" y2="${Y(opt.ref)}" class="ref"/>`;
    if (opt.xFmt) { const xv = small ? [x0, x1] : [x0, (x0 + x1) / 2, x1], an = small ? ['start', 'end'] : ['start', 'middle', 'end']; xv.forEach((v, i) => { h += `<text x="${X(v)}" y="${H - 8}" text-anchor="${an[i]}">${esc(opt.xFmt(v))}</text>`; }); }
    const ends = [];
    for (const s of series) {
      if (!s.pts.length) continue;
      const d = s.pts.map((p, i) => (i ? 'L' : 'M') + X(p[0]).toFixed(1) + ' ' + Y(p[1]).toFixed(1)).join(' ');
      if (s.area) h += `<path d="${d} L${X(s.pts[s.pts.length - 1][0]).toFixed(1)} ${H - pad.b} L${X(s.pts[0][0]).toFixed(1)} ${H - pad.b} Z" fill="${s.color}" fill-opacity=".12"/>`;
      h += `<path d="${d}" fill="none" stroke="${s.color}" stroke-width="2"${s.dash ? ' stroke-dasharray="5 4"' : ''} stroke-linejoin="round" stroke-linecap="round"/>`;
      const l = s.pts[s.pts.length - 1];
      h += `<circle cx="${X(l[0])}" cy="${Y(l[1])}" r="4.5" fill="${s.color}" stroke="var(--panel)" stroke-width="2"/>`;
      if (lab && s.lab != null) ends.push({ x: X(l[0]) + 10, y: Y(l[1]) + 4, t: s.lab });
    }
    ends.sort((a, b) => a.y - b.y); for (let i = 1; i < ends.length; i++) if (ends[i].y - ends[i - 1].y < 16) ends[i].y = ends[i - 1].y + 16;
    for (const e of ends) h += `<text x="${e.x}" y="${e.y}" class="lab">${esc(e.t)}</text>`;
    svg.innerHTML = h + '<g class="hov"></g>';
    geo = { X, Y, W, H, pad };
  };
  const ro = new ResizeObserver(draw); ro.observe(el); S.ros.push(ro);
  if (!tip) return;
  const hide = () => { tip.hidden = true; const g = svg.querySelector('.hov'); if (g) g.innerHTML = ''; };
  const move = e => {
    if (!geo || !xs.length) return;
    const mx = e.clientX - svg.getBoundingClientRect().left;
    if (mx < geo.pad.l - 12 || mx > geo.W - geo.pad.r + 12) return hide();
    let best = xs[0]; for (const x of xs) if (Math.abs(geo.X(x) - mx) < Math.abs(geo.X(best) - mx)) best = x;
    const cx = geo.X(best);
    let g = `<line x1="${cx}" x2="${cx}" y1="${geo.pad.t}" y2="${geo.H - geo.pad.b}" class="cross"/>`, rows = '';
    for (const s of series) {
      const p = s.pts.find(q => q[0] === best); if (!p) continue;
      g += `<circle cx="${cx}" cy="${geo.Y(p[1])}" r="5" fill="${s.color}" stroke="var(--panel)" stroke-width="2"/>`;
      rows += `<div><i${s.dash ? ' class="d"' : ''} style="border-color:${s.color}"></i>${esc(s.name)} : <b>${esc(opt.yFmt ? opt.yFmt(p[1]) : f1(p[1]))}</b></div>`;
    }
    const hv = svg.querySelector('.hov'); if (hv) hv.innerHTML = g;
    tip.innerHTML = `<p>${esc(opt.xTip ? opt.xTip(best) : best)}</p>${rows}`; tip.hidden = false;
    const tw = tip.offsetWidth; let left = cx + 14; if (left + tw > geo.W) left = cx - 14 - tw;
    tip.style.left = Math.max(0, left) + 'px'; tip.style.top = geo.pad.t + 'px';
  };
  svg.addEventListener('pointermove', move); svg.addEventListener('pointerdown', move); svg.addEventListener('pointerleave', hide);
}
const fig = (id, legend, h) => `<div class="fig" id="${id}" style="min-height:${h || 260}px"><svg aria-hidden="true"></svg><div class="tip" hidden></div></div>${legend ? `<div class="legend">${legend.map(([c, t, d]) => `<span><i${d ? ' class="d"' : ''} style="border-color:${c}"></i>${esc(t)}</span>`).join('')}</div>` : ''}`;
const twin = (head, rows) => `<details class="twin"><summary>Voir les valeurs</summary><div class="scroll"><table><thead><tr>${head.map((t, i) => `<th${i ? ' class="n"' : ''}>${esc(t)}</th>`).join('')}</tr></thead><tbody>${rows.map(r => `<tr>${r.map((v, i) => `<td${i ? ' class="n"' : ''}>${esc(v)}</td>`).join('')}</tr>`).join('')}</tbody></table></div></details>`;
const sday = t => new Date(t).toLocaleDateString('fr-FR', { day: 'numeric', month: 'short' });

/* ---------- tableaux ---------- */
const scaleHead = () => `<span class="sc" title="Point : ton winrate. Bande : intervalle de confiance à 95 %."><i>0</i><i>50 %</i><i>100 %</i></span>`;
function facet(title, rows, note, unit) {
  const body = rows.filter(r => r[1].length).map(([label, list, lh]) => { const s = wl(list); return `<tr><td>${lh || esc(label)}</td><td class="n">${s.n}</td><td class="n">${s.w}–${s.l}${s.d ? '–' + s.d : ''}</td><td class="n">${pc(s.n ? s.w / s.n : null)}</td><td class="barc" data-l="Winrate et intervalle 95 %">${wrBar(s.w, s.n)}</td></tr>`; }).join('');
  if (!body) return '';
  return `<div class="card"><h3>${esc(title)}</h3>${note ? `<p class="note">${note}</p>` : ''}<div class="scroll"><table><thead><tr><th></th><th class="n">${unit || 'Parties'}</th><th class="n">V–D</th><th class="n">Winrate</th><th class="barc">${scaleHead()}</th></tr></thead><tbody>${body}</tbody></table></div></div>`;
}
function dv(d, p) {
  if (d == null) return '<span class="dv"><span class="dvt">–</span></span>';
  const w = Math.max(Math.round(d * 100) ? 4 : 0, Math.min(1, Math.abs(d) / 0.25) * 50); // pleine barre à ±25 pts
  return `<span class="dv"><span class="dvb" aria-hidden="true"><i class="${d >= 0 ? 'p' : 'q'}" style="width:${w.toFixed(1)}%"></i></span><span class="dvt">${pts(d)}${p === undefined ? '' : sig(p)}</span></span>`;
}
const bucket = (list, f, order) => { const m = new Map(); for (const x of list) { const k = f(x); if (k == null) continue; if (!m.has(k)) m.set(k, []); m.get(k).push(x); } const out = [...m]; if (order) out.sort((a, b) => order.indexOf(a[0]) - order.indexOf(b[0])); else out.sort((a, b) => b[1].length - a[1].length); return out; };
function empty(msg) { return `<div class="empty">${msg}</div>`; }
const noData = () => empty(G.length || M.length || POOL.length ? 'Aucune partie ne correspond aux filtres choisis.' : 'Aucune partie pour l’instant. Va dans <a href="#importer">Importer</a> pour récupérer tes parties endstep.');
// champ de recherche en pastille (filtre un tableau)
const SRCH = (id, v, ph) => `<label class="pill srch"><svg aria-hidden="true" width="16" height="16" viewBox="0 0 24 24"><circle cx="10.5" cy="10.5" r="6.5" fill="none" stroke="currentColor" stroke-width="2.4"/><path d="M15.5 15.5L21 21" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/></svg><span class="sr-only">${esc(ph)}</span><input id="${id}" value="${esc(v)}" placeholder="${esc(ph)}" autocomplete="off" spellcheck="false"></label>`;
const vhead = (title, lede, side) => `<div class="vhead${side && side.startsWith('<div class="hero-c') ? ' hero' : ''}"><div><h2>${String(title).replace(/ :/g, '\u00a0:')}</h2>${lede ? `<p class="lede">${lede}</p>` : ''}</div>${side || ''}</div>`;

/* ---------- vue d'ensemble ---------- */
function resSq(x) {
  const isM = Array.isArray(x._games);
  const opp = isM ? x._opp : x.opp, oc = isM ? x._oppCmd : x.oppCmd, sc = isM ? fmtScore(x.score) : '';
  const t = `${sday(x._t)} : ${RW[x.res] || 'résultat inconnu'}${sc ? ' ' + sc : ''}${opp ? ' contre ' + opp : ''}${oc ? ' (' + oc + ')' : ''}`;
  return `<span class="r ${x.res || ''}" title="${esc(t)}">${RL(x.res)}</span>`;
}
function vApercu() {
  const Mf = MF(), Gf = GF();
  if (!Mf.length && !Gf.length) return noData();
  const ms = wl(Mf), gs = wl(Gf);
  const chron = (Mf.length ? Mf : Gf).slice().sort((a, b) => b._t - a._t);
  let streak = 0; const s0 = chron[0] && chron[0].res; for (const x of chron) { if (x.res === s0) streak++; else break; }
  let best = 0, cur = 0; for (const x of chron.slice().reverse()) { if (x.res === 'W') { cur++; best = Math.max(best, cur); } else cur = 0; }
  const rated = Mf.filter(m => rating(m) != null).sort((a, b) => a._t - b._t);
  const rNow = rated.length ? rating(rated[rated.length - 1]) : null;
  const r30 = rated.filter(m => m._t >= Date.now() - 30 * DAY);
  const rD = r30.length ? r30.reduce((a, m) => a + (ratingDelta(m) || 0), 0) : null;
  const durs = Gf.map(g => g.dur).filter(Boolean);
  const main = gs.n ? gs : ms, [lo, hi] = wilson(main.w, main.n);
  const deck = S.f.deck;
  const title = `${deck ? `Avec ${esc(shortDeck(deck))}, tu` : 'Tu'} gagnes ${pc(main.w / main.n)} de tes ${gs.n ? 'parties' : 'matchs'}`;
  const lede = (gs.n ? `${plural(gs.n, 'partie lue', 'parties lues')} carte par carte${ms.n ? ` sur ${plural(ms.n, 'match')}` : ''}. ` : `${plural(ms.n, 'match importé', 'matchs importés')}, sans replay lu pour l’instant. `)
    + (main.n >= 5 ? `Ton vrai winrate se situe probablement entre <b>${pc(lo)}</b> et <b>${pc(hi)}</b>.` : 'Il faudra quelques parties de plus pour des stats fiables.');
  const fl = chron.slice(0, 20).reverse();
  const form = fl.length ? `<div class="form"><span>${fl.length > 1 ? `Tes ${fl.length} derniers ${Mf.length ? 'matchs' : 'parties'}, du plus ancien au plus récent` : 'Ton dernier match'}</span><div>${fl.map(resSq).join('')}</div></div>` : '';
  const now = Date.now(), m30 = wl(Mf.filter(m => m._t >= now - 30 * DAY)), mOld = wl(Mf.filter(m => m._t < now - 30 * DAY));
  const chg = m30.n >= 3 && mOld.n >= 3 ? (d => `<span class="${d >= 0 ? 'up' : 'dn'}">${pts(d)}</span> sur les 30 derniers jours`)(m30.w / m30.n - mOld.w / mOld.n) : '';
  const kpi = (lab, v, ...subs) => `<div class="kpi"><span>${lab}</span><b>${v}</b>${subs.filter(Boolean).map(s => `<small>${s}</small>`).join('')}</div>`;
  const u = t => `<span class="u">${t}</span>`;
  let h = `<div class="vhead"><div><h2>${title}</h2><p class="lede">${lede}</p>${ignoredNote()}</div>${form}</div>`;
  h += `<div class="kpis">
    ${kpi('Matchs gagnés', ms.n ? pc(ms.w / ms.n) : '–', ms.n ? `${ms.w} gagnés, ${ms.l} perdus${ms.d ? ', ' + plural(ms.d, 'nul') : ''}` : 'aucun match importé', chg)}
    ${kpi(RKEY === 'rankedScoreAfter' ? 'Score classé' : 'Classement', rNow != null ? Math.round(rNow) : '–', rD != null ? `<span class="${rD >= 0 ? 'up' : 'dn'}">${rD >= 0 ? '+' : '−'}${Math.abs(Math.round(rD))}</span> sur les 30 derniers jours` : 'pas encore de match classé')}
    ${kpi('Série en cours', streak ? streak + u(' ' + (s0 === 'W' ? (streak > 1 ? 'victoires' : 'victoire') : s0 === 'L' ? (streak > 1 ? 'défaites' : 'défaite') : (streak > 1 ? 'nuls' : 'nul'))) : '–', best ? `record : ${plural(best, 'victoire')} d'affilée` : 'pas encore de victoire')}
    ${kpi('Durée d’une partie', durs.length ? Math.round(avg(durs) / 60) + u(' min') : '–', Gf.length ? `${f1(avg(Gf.map(g => rnd(g.turns)).filter(Boolean)))} tours en moyenne` : '')}
  </div>`;
  const gc = Gf.slice().sort((a, b) => a._t - b._t);
  const hasWr = gc.length >= 4, hasR = rated.length >= 2;
  let w = 0; const cum = gc.map((g, i) => { if (isW(g)) w++; return [i + 1, 100 * w / (i + 1)]; });
  const roll = gc.map((g, i) => { const s = gc.slice(Math.max(0, i - 9), i + 1); return [i + 1, 100 * s.filter(isW).length / s.length]; });
  if (hasWr || hasR) {
    h += `<div class="charts${hasWr && hasR ? '' : ' one'}">`;
    if (hasWr) h += `<div class="card"><h3>Sur tes 10 dernières parties : ${Math.round(roll[roll.length - 1][1])} % de victoires</h3>${fig('ch-wr', [['var(--acc)', 'Winrate sur les 10 dernières parties'], ['var(--mut)', 'Winrate depuis le début', 1]], 300)}${twin(['Partie', 'Date', 'Résultat', '10 dernières', 'Depuis le début'], gc.map((g, i) => [i + 1, sday(g._t), RW[g.res] || '?', Math.round(roll[i][1]) + ' %', Math.round(cum[i][1]) + ' %']).reverse())}</div>`;
    if (hasR) h += `<div class="card"><h3>${RKEY === 'rankedScoreAfter' ? 'Ton score classé' : 'Ton classement'}, match après match</h3>${fig('ch-rating', null, 300)}<p class="note">Après chaque match classé.</p>${twin(['Date', 'Adversaire', 'Classement', 'Variation'], rated.map(m => { const d = ratingDelta(m); return [sday(m._t), m._opp || '?', Math.round(rating(m)), d == null ? '–' : (d >= 0 ? '+' : '−') + Math.abs(Math.round(d))]; }).reverse())}</div>`;
    h += '</div>';
  }
  const ins = insights(Mf, Gf);
  h += `<h3 class="sec">Ce que disent tes chiffres</h3>` + (ins.length ? `<div class="ins">${ins.map(x => `<div><b>${x.f}</b><p>${x.t}${x.s || ''}</p></div>`).join('')}</div>${ins.some(x => x.s) ? '<p class="note">● : différence nette, très peu probable par hasard. ○ : tendance, à confirmer avec plus de parties.</p>' : ''}` : '<p class="note">Il faut encore quelques parties pour tirer des conclusions.</p>');
  const byDeck = bucket([...Mf, ...Gf.filter(g => !g.m)], x => x._deck || x.deck);
  h += `<div class="card" style="margin-top:20px"><h3>Tes decks côte à côte</h3><p class="note">Chaque deck est reconnu par son commandant, quel que soit son nom sur endstep. On the play : ton winrate quand tu commences. Durée : en tours. Mulligans : moyenne par partie. Commandant : tour moyen de son premier lancement.</p><div class="scroll"><table class="stack"><thead><tr><th>Deck</th><th class="n">Matchs</th><th class="n">WR matchs</th><th class="n">Parties</th><th class="n">WR parties</th><th class="n">On the play</th><th class="n">Durée</th><th class="n">Mulligans</th><th class="n">Commandant</th><th class="barc">${scaleHead()}</th></tr></thead><tbody>${byDeck.map(([d]) => { const mm = wl(Mf.filter(m => m._deck === d)), dg = Gf.filter(g => g.deck === d), gg = wl(dg), pp = wl(dg.filter(g => g.play === 'play')), tA = avg(dg.map(g => rnd(g.turns)).filter(Boolean)), cA = avg(dg.map(g => (g.cmdCasts || [])[0]).filter(x => x != null).map(rnd)); return `<tr><td class="nm"><div class="nmw">${cmdThumb(d)}<div><span class="cn">${tailPips(d, idPips(DECKID.get(d)))}</span>${DNAMES.get(d) && (DNAMES.get(d).size > 1 || !DNAMES.get(d).has(d)) ? `<br><small>sur endstep : ${dnames(d)}</small>` : ''}</div></div></td><td class="n">${mm.n}</td><td class="n">${pc(mm.n ? mm.w / mm.n : null)}</td><td class="n">${gg.n}</td><td class="n">${pc(gg.n ? gg.w / gg.n : null)}</td><td class="n">${pc(pp.n ? pp.w / pp.n : null)}</td><td class="n">${tA == null ? '–' : f1(tA) + '\u00a0tours'}</td><td class="n">${dg.length ? f1(avg(dg.map(g => g.mull || 0))) : '–'}</td><td class="n">${cA == null ? '–' : 'tour\u00a0' + f1(cA)}</td><td class="barc" data-l="Winrate en parties et intervalle 95 %">${wrBar(gg.w, gg.n)}</td></tr>`; }).join('')}</tbody></table></div></div>`;
  const months = bucket(Mf.length ? Mf : Gf, x => new Date(x._t).toISOString().slice(0, 7)).sort((a, b) => b[0].localeCompare(a[0])).slice(0, 12).map(([k, v]) => [new Date(k + '-01T12:00:00').toLocaleDateString('fr-FR', { month: 'long', year: 'numeric' }), v]);
  h += facet('Par mois', months, '', Mf.length ? 'Matchs' : 'Parties');
  setTimeout(() => {
    if (hasWr) chart('ch-wr', [{ name: '10 dernières', color: 'var(--acc)', pts: roll, lab: Math.round(roll[roll.length - 1][1]) + ' %' }, { name: 'Depuis le début', color: 'var(--mut)', pts: cum, dash: 1, lab: Math.round(cum[cum.length - 1][1]) + ' %' }], { yMin: 0, yMax: 100, yTicks: [0, 25, 50, 75, 100], ref: 50, yFmt: v => Math.round(v) + ' %', xFmt: v => 'partie ' + Math.round(v), xTip: v => { const g = gc[v - 1]; return `Partie ${v}, ${sday(g._t)} : ${(RW[g.res] || '?').toLowerCase()}${g.oppCmd ? ' contre ' + g.oppCmd : ''}`; }, endLabels: 1 });
    if (hasR) chart('ch-rating', [{ name: RKEY === 'rankedScoreAfter' ? 'Score' : 'Classement', color: 'var(--acc)', pts: rated.map((m, i) => [i + 1, rating(m)]), area: 1, lab: String(Math.round(rNow)) }], { padL: 48, yFmt: v => String(Math.round(v)), xFmt: v => { const m = rated[Math.min(rated.length - 1, Math.max(0, Math.round(v) - 1))]; return m ? sday(m._t) : ''; }, xTip: v => { const m = rated[v - 1]; const d = ratingDelta(m); return `${sday(m._t)}, ${(RW[m.res] || '?').toLowerCase()} contre ${m._opp || '?'}${d != null ? ` (${d >= 0 ? '+' : '−'}${Math.abs(Math.round(d))})` : ''}`; }, endLabels: 1 });
  });
  return h;
}

function ignoredNote() {
  const L = M.filter(m => inF(m, 1, true) && (m._junk || hidden.has('m:' + m.id)));
  if (!L.length) return '';
  const byDeck = bucket(L.filter(m => m._junk === 'deck'), m => m.deckName || m._deck), ng = L.filter(m => m._junk === 'nogame').length, rq = L.filter(m => m._junk === 'rapide').length, hd = L.filter(m => !m._junk).length;
  const parts = byDeck.map(([d, l]) => `${plural(l.length, 'match')} avec le deck «\u00a0${esc(d)}\u00a0»`);
  if (ng) parts.push(`${plural(ng, 'match')} sans jeu (abandon immédiat)`);
  if (rq) parts.push(`${plural(rq, 'abandon rapide', 'abandons rapides')} (partie normale, avant ton tour ${QUICK + 1})`);
  if (hd) parts.push(`${plural(hd, 'match masqué', 'matchs masqués')} par toi`);
  return `<p class="note ign">Non comptés : ${parts.join(', ')}. <a href="#historique" data-showhid>Voir ou changer</a></p>`;
}
function insights(Mf, Gf) {
  const out = [], gs = wl(Gf), base = gs.n ? gs.w / gs.n : null;
  const P = wl(Gf.filter(g => g.play === 'play')), D = wl(Gf.filter(g => g.play === 'draw'));
  if (P.n >= 4 && D.n >= 4) out.push({ f: pc(P.w / P.n), t: `de victoires quand tu commences (<strong>on the play</strong>, ${P.n} parties), contre ${pc(D.w / D.n)} on the draw (${D.n}).`, s: sig(pval(P.w, P.n, D.w, D.n)) });
  const m0 = wl(Gf.filter(g => !g.mull)), m1 = wl(Gf.filter(g => g.mull > 0));
  if (m0.n >= 4 && m1.n >= 3) out.push({ f: pc(m1.w / m1.n), t: `de victoires <strong>après un mulligan</strong> (${m1.n} parties), contre ${pc(m0.w / m0.n)} sans mulligan.`, s: sig(pval(m1.w, m1.n, m0.w, m0.n)) });
  const deck = S.f.deck || topDeck(Gf);
  if (deck) {
    const cand = cardRows(Gf.filter(g => g.deck === deck)).filter(r => r.seen >= 4 && r.notSeen >= 4 && r.delta != null && !r.cmd);
    // seulement les écarts qui ne viennent probablement pas du hasard, en tenant compte du nombre de cartes comparées
    const rows = cand.filter(r => r.p != null && r.p < 0.05 / Math.max(1, cand.length)).sort((a, b) => b.delta - a.delta);
    if (rows.length) {
      const b = rows[0], w = rows[rows.length - 1];
      if (b.delta > 0) out.push({ f: pts(b.delta), t: `de winrate quand tu vois <strong>${esc(b.name)}</strong>${glue(costPips(b.name), ',')} ta carte qui pèse le plus avec ${esc(shortDeck(deck))} (${pc(b.seenWr)} de victoires).`, s: sig(b.p) });
      if (w.delta < 0) out.push({ f: pts(w.delta), t: `de winrate quand tu vois <strong>${esc(w.name)}</strong>${glue(costPips(w.name), ',')} celle qui déçoit le plus (${pc(w.seenWr)} de victoires).`, s: sig(w.p) });
    }
  }
  const mu = bucket(Gf.filter(g => g.oppCmd), g => g.oppCmd).filter(([, l]) => wl(l).n >= 6).map(([k, l]) => { const s = wl(l); return [k, s.w / s.n, s.n]; });
  if (mu.length >= 2) {
    mu.sort((a, b) => a[1] - b[1]); const a = mu[0], z = mu[mu.length - 1];
    out.push({ f: pc(a[1]), t: `contre <strong>${esc(a[0])}</strong>${glue(cmdPips(a[0]), ',')} ton matchup le plus dur (${a[2]} parties).` });
    out.push({ f: pc(z[1]), t: `contre <strong>${esc(z[0])}</strong>${glue(cmdPips(z[0]), ',')} ton matchup le plus facile (${z[2]} parties).` });
  }
  const wT = avg(Gf.filter(isW).map(g => rnd(g.turns)).filter(Boolean)), lT = avg(Gf.filter(g => g.res === 'L').map(g => rnd(g.turns)).filter(Boolean));
  if (wT && lT && gs.n >= 6) out.push({ f: `${f1(wT)} tours`, t: `pour gagner, en moyenne. Tes défaites durent ${f1(lT)} tours.` });
  const early = Gf.filter(g => g.cmdCasts && g.cmdCasts.length && rnd(g.cmdCasts[0]) <= 3), late = Gf.filter(g => !(g.cmdCasts && g.cmdCasts.length && rnd(g.cmdCasts[0]) <= 3));
  const e = wl(early), l = wl(late);
  if (e.n >= 3 && l.n >= 3) out.push({ f: pc(e.w / e.n), t: `de victoires quand ton commandant arrive <strong>avant ton tour 4</strong> (${e.n} parties), contre ${pc(l.w / l.n)} sinon.`, s: sig(pval(e.w, e.n, l.w, l.n)) });
  // la carte adverse qui fait le plus mal : hors terrains, et seulement si l'écart avec ton winrate habituel ne vient probablement pas du hasard
  // (corrigé pour le nombre de cartes comparées)
  const ocC = oppRows(Gf).filter(r => r.n >= 5 && (CINFO.get(r.name) || [])[1] !== 1);
  const oc = ocC.filter(r => base != null && (q => q != null && q < 0.05 / ocC.length)(pval(Math.round(r.wr * r.n), r.n, gs.w, gs.n))).sort((a, b) => a.wr - b.wr);
  if (oc.length && base != null && oc[0].wr < base) out.push({ f: pc(oc[0].wr), t: `de victoires quand l’adversaire joue <strong>${esc(oc[0].name)}</strong>${costPips(oc[0].name)} (${oc[0].n} parties) : la carte adverse qui te fait le plus mal.` });
  return out;
}

/* ---------- cartes dessinées, couleurs, tour par tour ---------- */
const FR_COL = { W: 'Blanc', U: 'Bleu', B: 'Noir', R: 'Rouge', G: 'Vert', C: 'Incolore' };
const COMBO = { WU: 'Azorius', UB: 'Dimir', BR: 'Rakdos', RG: 'Gruul', WG: 'Selesnya', WB: 'Orzhov', UR: 'Izzet', BG: 'Golgari', WR: 'Boros', UG: 'Simic', WUB: 'Esper', UBR: 'Grixis', BRG: 'Jund', WRG: 'Naya', WUG: 'Bant', WBG: 'Abzan', WUR: 'Jeskai', UBG: 'Sultai', WBR: 'Mardu', URG: 'Temur', WUBRG: 'Cinq couleurs', C: 'Incolore' };
const comboName = id => COMBO[id] || (id.length === 1 ? 'Mono-' + FR_COL[id].toLowerCase() : id.length === 4 ? 'Quatre couleurs, sans ' + FR_COL['WUBRG'.split('').find(c => !id.includes(c))].toLowerCase() : id);
const TY = [['Creature', 'Créature', 'Créatures'], ['Planeswalker', 'Planeswalker', 'Planeswalkers'], ['Battle', 'Bataille', 'Batailles'], ['Instant', 'Éphémère', 'Éphémères'], ['Sorcery', 'Rituel', 'Rituels'], ['Artifact', 'Artefact', 'Artefacts'], ['Enchantment', 'Enchantement', 'Enchantements'], ['Land', 'Terrain', 'Terrains']];
const typeFr = s => { const t = TY.find(([en]) => new RegExp('\\b' + en + '\\b').test(String(s || ''))); return t ? t[1] + (/\bLegendary\b/.test(String(s || '')) ? ' légendaire' : '') : ''; };
// classe de couleur d'une carte : W U B R G, M (multicolore), C (incolore), L (terrain), '' (inconnue)
function ccls(name) {
  const i = CINFO.get(name); if (!i) return '';
  if (i[1] === 1) return 'L';
  const c = colorsOf(name); if (c == null) return '';
  return !c ? 'C' : c.length > 1 ? 'M' : c;
}
const dot = name => { const c = ccls(name); return c ? `<i class="dot ${c}" aria-hidden="true"></i>` : ''; };
function mini(name) {
  const i = CINFO.get(name) || [];
  return `<div class="mini ${ccls(name)}"><b>${esc(name)}</b><div class="mini-f"><small>${esc(typeFr(i[2]))}</small>${costPips(name)}</div></div>`;
}
// une carte de la main de départ : son image, ou une petite carte dessinée si l'image manque
const handCard = name => imgUrl(name) ? `<button type="button" class="hc" data-cardpop="${esc(name)}" data-pv="${esc(name)}" aria-label="${esc(name)}">${cardPic(name)}</button>` : mini(name);
const chipAttr = name => ` data-cardpop="${esc(name)}" data-pv="${esc(name)}" tabindex="0"`;
function lifeSpark(g) {
  const a = Array.isArray(g.lifeMe) ? g.lifeMe : [], b = Array.isArray(g.lifeOpp) ? g.lifeOpp : [];
  const n = Math.max(a.length, b.length); if (n < 2) return '';
  const vals = [...a, ...b].filter(v => typeof v === 'number'); if (!vals.length) return '';
  const mx = Math.max(20, ...vals), mn = Math.min(0, ...vals);
  const pth = arr => arr.map((v, i) => typeof v === 'number' ? `${(i / (n - 1) * 100).toFixed(2)},${(38 - (v - mn) / ((mx - mn) || 1) * 36).toFixed(2)}` : null).filter(Boolean).join(' ');
  const ends = arr => { const v = arr.filter(x => typeof x === 'number'); return v.length ? `${v[0]} → ${v[v.length - 1]}` : '?'; };
  return `<div class="spark"><svg viewBox="0 0 100 40" preserveAspectRatio="none" aria-hidden="true"><line x1="0" x2="100" y1="${(38 - (0 - mn) / ((mx - mn) || 1) * 36).toFixed(2)}" y2="${(38 - (0 - mn) / ((mx - mn) || 1) * 36).toFixed(2)}" class="z" vector-effect="non-scaling-stroke"/><polyline points="${pth(a)}" fill="none" stroke="var(--acc)" stroke-width="2" stroke-linejoin="round" vector-effect="non-scaling-stroke"/><polyline points="${pth(b)}" fill="none" stroke="var(--neg)" stroke-width="2" stroke-dasharray="4 3" stroke-linejoin="round" vector-effect="non-scaling-stroke"/></svg><div class="legend"><span><i style="border-color:var(--acc)"></i>Tes points de vie : ${ends(a)}</span><span><i class="d" style="border-color:var(--neg)"></i>Les siens : ${ends(b)}</span></div></div>`;
}
function timeline(g) {
  const add = (m, k, v) => { if (!m.has(k)) m.set(k, []); m.get(k).push(v); };
  const myP = new Map(), myD = new Map(), opP = new Map();
  for (const [n, c] of Object.entries(g.cards || {})) { if (c.p != null) add(myP, c.p, n); if (c.d != null && c.d > 0) add(myD, c.d, n); }
  for (const [n, c] of Object.entries(g.oppCards || {})) if (c.p != null) add(opP, c.p, n);
  if (!myP.size && !opP.size) return '';
  const last = Math.max(g.turns || 0, ...myP.keys(), ...opP.keys());
  const meFirst = g.play === 'play' ? true : g.play === 'draw' ? false : null;
  const lm = Array.isArray(g.lifeMe) ? g.lifeMe : [], lo = Array.isArray(g.lifeOpp) ? g.lifeOpp : [];
  const chips = l => (l || []).map(n => `<span${chipAttr(n)}>${imgUrl(n) ? thumb(n, 'xs') : dot(n)}${esc(n)}</span>`).join('');
  let h = '<div class="tl" role="table" aria-label="Partie tour par tour"><div class="tl-h" role="row"><span role="columnheader">Tour</span><span role="columnheader">Toi</span><span role="columnheader">Adversaire</span></div>';
  for (let t = myP.has(0) || opP.has(0) ? 0 : 1; t <= last; t++) {
    const mine = meFirst == null || t === 0 ? null : (t % 2 === 1) === meFirst;
    const a = t > 0 ? lm[t - 1] : null, b = t > 0 ? lo[t - 1] : null, pa = t > 1 ? lm[t - 2] : null, pb = t > 1 ? lo[t - 2] : null;
    const pv = (a != null || b != null) && (t === 1 || a !== pa || b !== pb) ? `<small title="Points de vie à la fin du tour : toi, puis l'adversaire">PV ${a ?? '?'}–${b ?? '?'}</small>` : '';
    const d = myD.get(t);
    h += `<div class="tl-r${mine ? ' me' : ''}" role="row"><div class="tl-t" role="cell"><span><b>${t === 0 ? 'Avant' : 'T' + rnd(t)}</b> <small>${t === 0 ? 'la partie' : mine == null ? '' : mine ? 'toi' : 'adv.'}</small></span>${pv}</div><div class="tl-c" role="cell">${chips(myP.get(t))}${d ? `<small class="drw">Pioche : ${d.map(esc).join(', ')}</small>` : ''}</div><div class="tl-c" role="cell">${chips(opP.get(t))}</div></div>`;
  }
  return h + '</div>';
}

/* ---------- profil du deck ---------- */
const ccArt = parts => { const p = parts.filter(n => imgUrl(n)).slice(0, 2); return p.length ? `<div class="cc-art${p.length > 1 ? ' two' : ''}">${p.map(n => cardPic(n)).join('')}</div>` : ''; };
function deckProfile(Gd, R, noArt, noCurve) {
  const seen = new Set(); for (const g of Gd) for (const [n, c] of Object.entries(g.cards || {})) if (c.o || c.d != null || c.p != null) seen.add(n);
  const cmdName = bucket(Gd.filter(g => g.myCmd), g => g.myCmd)[0]?.[0] || '';
  const parts = cmdName ? cmdName.split(' + ') : [];
  for (const p of parts) seen.delete(p);
  const known = [...seen].filter(n => CINFO.has(n));
  let h = `<div class="profile${noCurve ? ' two' : ''}">`;
  // le commandant, dessiné comme une carte
  if (cmdName) {
    const id = identity([cmdName]);
    const cols = id && id !== 'C' ? id.split('').map(c => `var(--m${c})`) : ['var(--mC)'];
    const frame = cols.length > 1 ? `linear-gradient(135deg,${cols.join(',')})` : cols[0];
    const cast = Gd.filter(g => (g.cmdCasts || []).length), notCast = Gd.filter(g => !(g.cmdCasts || []).length);
    const t1 = avg(cast.map(g => rnd(g.cmdCasts[0])));
    const c = wl(cast), nc = wl(notCast), multi = Gd.filter(g => (g.cmdCasts || []).length >= 2).length;
    h += `<div class="cmdcard" style="--frameg:${frame}"><div class="cc-in">
      <div class="cc-head">${noArt ? '' : ccArt(parts)}<div class="cc-names">${parts.map(p => `<div class="cc-top"><b>${esc(p)}</b>${costPips(p)}</div>`).join('')}
      <div class="cc-type">${esc(typeFr((CINFO.get(parts[0]) || [])[2]) || 'Commandant')}, ton commandant</div></div></div>
      <div class="cc-box">
        ${rankTxt(R, cmdName) ? `<p>${rankTxt(R, cmdName)}</p>` : ''}
        <p>Lancé dans <b>${plural(cast.length, 'partie')}</b> sur ${Gd.length} (${pc(Gd.length ? cast.length / Gd.length : null)}).</p>
        ${t1 != null ? `<p>Premier lancement : <b>tour ${f1(t1)}</b> en moyenne.</p>` : ''}
        ${c.n && nc.n ? `<p>Quand il arrive en jeu, tu gagnes <b>${pc(c.w / c.n)}</b> des parties, contre ${pc(nc.w / nc.n)} sinon.${sig(pval(c.w, c.n, nc.w, nc.n))}</p>` : c.n ? `<p>Quand il arrive en jeu, tu gagnes <b>${pc(c.w / c.n)}</b> des parties.</p>` : ''}
        ${multi ? `<p>Relancé au moins une fois dans ${plural(multi, 'partie')}.</p>` : ''}
      </div></div></div>`;
  }
  h += curveTypes(known, 0, noCurve);
  return h + '</div>';
}

/* ---------- cartes ---------- */
function topDeck(list) { const b = bucket(list || GF(), g => g.deck); return b.length ? b[0][0] : ''; }
// une ligne par carte d'un de tes decks (tes mains seulement) : vue, main de départ, piochée, jouée, pas vue (même calcul que l'onglet Cartes, voir handStats)
function cardRows(Gd, R) {
  return handStats(handSides(Gd, 'me', R || cmdRatings(RF()))).map(h => ({ name: h.name, cmd: h.cmd, land: h.land, seen: h.hn, seenPct: h.seenPct, seenWr: h.hwr, notSeen: h.nn, notWr: h.nwr, delta: h.iwd, p: h.ip, oh: h.on, ohWr: h.owr, ohPWr: h.ohP.nd ? h.ohP.w / h.ohP.nd : null, ohPNd: h.ohP.nd, ohDWr: h.ohD.nd ? h.ohD.w / h.ohD.nd : null, ohDNd: h.ohD.nd, gd: h.gn, gdWr: h.gwr, pl: h.pn, plWr: h.pwr, td: h.tdv, tp: h.tpv, dead: h.deadR, cast: h.cast, seenNd: h.seen.nd, ohNd: h.oh.nd, gdNd: h.gd.nd, hs: h.hs, hp: h.hp }));
}
function vCartes() {
  const all = GF();
  if (!all.length) return noData();
  const deck = S.f.deck || topDeck(all);
  const Gd = all.filter(g => g.deck === deck);
  const s = wl(Gd), R = cmdRatings(RF());
  const base = cardRows(Gd, R);
  const top = null;
  const q = S.cardQ.toLowerCase();
  const PM = powerMap();
  for (const r of base) { const e = PM.get(r.name), i = CINFO.get(r.name) || []; r.pwO = e ? e.pw : null; r.pw = r.pwO ? r.pwO.note : null; r.rel = r.pwO ? r.pwO.rel : null; r.cmc = typeof i[0] === 'number' ? i[0] : null; r.tcls = tyClass(i[2]); }
  const DP = deckPower(Gd, PM);
  for (const r of base) { r.dp = DP.get(r.name) || null; r.dpv = r.dp ? r.dp.pw.note : null; r.eff = deckPw(r.pwO, r.dp); }
  const nDiff = base.filter(r => r.dp && r.dp.diff && !r.land).length;
  const weak = r => !r.cmd && !r.land && r.eff && r.eff.sure < 0, pil = r => !r.cmd && !r.land && r.eff && r.eff.sure > 0;
  const rows = base.filter(r => (!q || r.name.toLowerCase().includes(q)) && r.seen >= S.cardMin && !(S.noLands && r.land));
  const k = S.cs.k, d = S.cs.d;
  rows.sort((a, b) => k === 'name' ? d * a.name.localeCompare(b.name) : (d * ((a[k] ?? -9) - (b[k] ?? -9)) || b.seen - a.seen));
  const cols = [['name', 'Carte', ''], ['pw', 'Puissance', 'n', 'Note de la carte sur 100, d’après toutes les parties du groupe (50 = neutre)'], ['rel', 'Fiabilité', '', 'Nombre de parties derrière la note'], ['dpv', 'Dans ce deck', 'n', 'La même note, calculée seulement sur les parties de ce deck'], ['ohPWr', 'Main de départ<br><small>on the play</small>', 'n', 'Ton winrate quand la carte était dans ta main de départ et que tu commençais'], ['ohDWr', 'Main de départ<br><small>on the draw</small>', 'n', 'Ton winrate quand la carte était dans ta main de départ et que tu jouais en second'], ['gdWr', 'Piochée', 'n', 'Ton winrate quand tu l’as piochée en cours de partie'], ['cast', 'Jouée quand vue', 'n', 'Part des parties où, après l’avoir vue, tu l’as jouée']];
  const th = cols.map(([key, t, c, tip]) => `<th class="${c}" data-k="${key}"${tip ? ` title="${tip}"` : ''} aria-sort="${k === key ? (d > 0 ? 'ascending' : 'descending') : 'none'}" tabindex="0">${t}${k === key ? (d > 0 ? ' ▲' : ' ▼') : ''}</th>`).join('');
  const body = rows.map(r => `<tr${r.cmd ? ' class="cmdrow"' : ''}><td class="nm"><div class="nmw cp" data-cardpop="${esc(r.name)}" tabindex="0">${thumb(r.name)}<div><span class="cn">${tailPips(r.name, costPips(r.name))}</span>${r.cmd ? '<span class="tag">commandant</span>' : ''}${weak(r) ? '<span class="vd v1">À revoir</span>' : pil(r) ? '<span class="vd v3">Pilier</span>' : ''}<small class="ty">${esc(r.land ? 'Terrain' : tyClassFr(r.tcls) || 'Type inconnu')}${r.cmc != null && !r.land ? ` · coût ${r.cmc}` : ''} · vue ${plural(r.seen, 'fois', 'fois')} (${pc(r.seenPct)} de tes parties)</small></div></div></td><td class="n">${r.pwO ? pwB(r.pwO) : '<small>pas de données</small>'}</td><td>${r.pwO ? `${stars(r.pwO.stars, r.pwO.rel)}<small class="rel">${plural(r.pwO.rel, 'partie')} · entre ${r.pwO.lo} et ${r.pwO.hi}</small>` : ''}</td><td class="n">${dpCell(r.dp)}</td><td class="n">${wrB(r.ohPWr, r.ohPNd)}</td><td class="n">${wrB(r.ohDWr, r.ohDNd)}</td><td class="n">${wrB(r.gdWr, r.gdNd)}</td><td class="n">${prB(r.cast)}</td></tr>`).join('');
  const lede = `${plural(s.n, 'partie analysée', 'parties analysées')}, ${pc(s.n ? s.w / s.n : null)} de victoires.${(t => t ? ` Ta carte la plus sûre : <b>${esc(t.name)}</b> (${t.pwO.note}/100, ${rangeTxt(t.pwO)}).` : ' Aucune carte ne se détache encore de façon sûre : il faut plus de parties.')(base.filter(r => !r.cmd && !r.land && r.pwO && r.pwO.sure > 0).sort((a, b) => b.pwO.lo - a.pwO.lo)[0])}${DNAMES.get(deck) && DNAMES.get(deck).size ? ` Sur endstep : ${dnames(deck)}.` : ''}`;
  const hero = heroPic(deck);
  // choix rapide du deck : tes decks les plus joués, en vignettes
  const mine = DECKS.map(dn => { const gs = all.filter(g => g.deck === dn), x = wl(gs); return { dn, n: x.n, w: x.w }; }).filter(x => x.n).sort((a, b) => b.n - a.n).slice(0, 8);
  const chips = mine.length > 1 ? `<div class="dchips" role="tablist" aria-label="Tes decks">${mine.map(x => `<button class="dchip${x.dn === deck ? ' on' : ''}" data-deck="${esc(x.dn)}" role="tab" aria-selected="${x.dn === deck}">${thumb(x.dn.split(' + ')[0])}<span><b>${esc(x.dn.split(' + ').map(c => c.split(',')[0]).join(' + '))}</b><small>${plural(x.n, 'partie')} · ${pc(x.n ? x.w / x.n : null)} de victoires</small></span></button>`).join('')}</div>` : '';
  const nW = rows.filter(weak).length, nP = rows.filter(pil).length;
  // le winrate du joueur avec ce deck, ses 10 dernières parties, et ce qui a changé depuis sa dernière session
  const dec = Gd.filter(isDec).sort((a, b) => a._t - b._t), wr = dec.length ? dec.filter(g => g.res === 'W').length / dec.length : null;
  const l10 = dec.slice(-10), w10 = l10.length ? l10.filter(g => g.res === 'W').length / l10.length : null;
  const snap = loadSnap(), sd = snap && snap.d && snap.d[deck], sn = sd ? dec.length - sd[0] : null, sw = sd ? dec.filter(g => g.res === 'W').length - sd[1] : null;
  const before = sd && sd[0] ? sd[1] / sd[0] : null, dWr = before != null && wr != null && sn > 0 ? Math.round(100 * (wr - before)) : null;
  const arrow = v => v == null || !v ? '' : `<span class="dl ${v > 0 ? 'up' : 'dn'}">${v > 0 ? '+' : '−'}${Math.abs(v)} pts</span>`;
  const kp = `<div class="kpis dk-k"><div class="kpi big"><span>Ton winrate avec ce deck</span><b>${pc(wr)}</b><small>${s.w} victoires, ${s.l} défaites${s.d ? `, ${s.d} nuls` : ''}</small></div>
    <div class="kpi"><span>Tes 10 dernières parties</span><b>${pc(w10)}</b><small>${l10.filter(g => g.res === 'W').length} victoires sur ${l10.length}${w10 != null && wr != null && dec.length > 10 ? ` · ${arrow(Math.round(100 * (w10 - wr)))} par rapport à ta moyenne` : ''}</small></div>
    <div class="kpi"><span>Depuis ta dernière session</span><b>${sn > 0 ? `${sw}–${sn - sw}` : '–'}</b><small>${sn > 0 ? `${plural(sn, 'partie')} depuis le ${esc(new Date(snap.at).toLocaleDateString('fr-FR', { day: 'numeric', month: 'short' }))}${dWr != null ? ` · winrate ${arrow(dWr) || 'stable'}` : ''}` : sd ? 'pas de nouvelle partie avec ce deck' : 'visible à ta prochaine synchro'}</small></div>
    <div class="kpi"><span>Tes cartes</span><b>${nP}<small style="display:inline"> pilier${nP > 1 ? 's' : ''}</small></b><small>${plural(nW, 'carte', 'cartes')} à revoir · ${plural(base.filter(r => !r.land && !r.cmd).length, 'sort')} vus</small></div></div>`;
  // progression : une colonne par session (jour joué), la hauteur = winrate du jour
  const days = bucket(dec, g => { const t = new Date(g._t); return t.getFullYear() + '-' + String(t.getMonth() + 1).padStart(2, '0') + '-' + String(t.getDate()).padStart(2, '0'); }).sort((a, b) => a[0] < b[0] ? -1 : 1).slice(-14);
  const prog = days.length > 1 ? `<div class="card"><h3>Ta progression, session par session</h3><p class="note">Une colonne par jour joué avec ce deck (${days.length > 13 ? 'les 14 derniers' : 'tous'}) : la hauteur est ton winrate ce jour-là, le chiffre en dessous tes victoires–défaites. Le trait pointillé : 50 %.</p><div class="sess" role="img" aria-label="Winrate par session">${days.map(([dk, gs]) => { const w = gs.filter(g => g.res === 'W').length, r = w / gs.length; return `<div class="ss" title="${esc(new Date(dk + 'T12:00').toLocaleDateString('fr-FR', { weekday: 'long', day: 'numeric', month: 'long' }))} : ${w} victoire${w > 1 ? 's' : ''} sur ${gs.length} (${pc(r)})"><span>${pc(r)}</span><div class="sb"><i class="${r >= .5 ? 'w' : 'l'}" style="height:${Math.max(3, 100 * r).toFixed(1)}%"></i></div><small>${esc(new Date(dk + 'T12:00').toLocaleDateString('fr-FR', { day: 'numeric', month: 'short' }))}<br>${w}–${gs.length - w}</small></div>`; }).join('')}</div></div>` : '';
  // les notes des cartes de ce deck qui ont bougé depuis la dernière session
  const mv = snap && snap.notes ? base.filter(r => !r.land && !r.cmd && r.pwO).map(r => { const o = snap.notes[r.name]; if (!o) return sn > 0 ? { name: r.name, pw: r.pwO, d: null } : null; const dd = r.pw - o[0]; return dd && r.rel > o[1] ? { name: r.name, pw: r.pwO, d: dd } : null; }).filter(Boolean).sort((a, b) => (b.d == null) - (a.d == null) || Math.abs(b.d) - Math.abs(a.d)).slice(0, 10) : [];
  const moved = mv.length ? `<div class="card"><h3>Tes cartes qui ont bougé depuis ta dernière session</h3><p class="note">Notes de puissance recalculées avec les nouvelles parties du groupe. Une session déplace souvent une note de quelques points par hasard : seuls les gros écarts répétés comptent. Clique sur une carte pour sa fiche.</p><div class="sugs">${mv.map(c => `<button type="button" class="sug" data-cardpop="${esc(c.name)}">${thumb(c.name, 'sm')}<span>${esc(c.name)}</span><b>${c.pw.note}</b>${c.d == null ? '<span class="dl nw">nouvelle</span>' : `<span class="dl ${c.d > 0 ? 'up' : 'dn'}">${c.d > 0 ? '+' : '−'}${Math.abs(c.d)}</span>`}</button>`).join('')}</div></div>` : '';
  return vhead(esc(deck) + idPips(DECKID.get(deck), 1), lede, hero) + chips + kp + `<div class="dk-two">${prog}${moved}</div>` + `<h3 class="sec">Carte par carte</h3><div class="card"><div class="ktools">${SRCH('c-q', S.cardQ, 'Filtrer par nom')}<label class="pill${S.cardMin ? ' on' : ''}"><span>Vue au moins</span><select id="c-min">${[0, 3, 5, 10, 20].map(v => `<option value="${v}"${S.cardMin === v ? ' selected' : ''}>${v === 0 ? 'toutes' : v + ' fois'}</option>`).join('')}</select></label><label class="pill chk${S.noLands ? ' on' : ''}"><input type="checkbox" id="c-lands"${S.noLands ? ' checked' : ''}> Masquer les terrains</label>${nW || nP ? `<span class="note">${nP ? plural(nP, 'pilier') : ''}${nP && nW ? ' · ' : ''}${nW ? plural(nW, 'carte', 'cartes') + ' à revoir' : ''}</span>` : ''}</div>
    <p class="note">${nDiff ? `${plural(nDiff, 'carte se comporte', 'cartes se comportent')} nettement autrement dans ce deck que dans le reste du groupe (marquées « Différente ici »).` : 'Aucune carte ne se comporte, de façon sûre, autrement dans ce deck que dans le reste du groupe : les écarts entre « Puissance » et « Dans ce deck » peuvent tous venir du hasard pour l’instant.'}</p>
    ${rows.length ? `<div class="scroll"><table class="stack sortable pwt" id="c-table"><thead><tr>${th}</tr></thead><tbody>${body}</tbody></table></div><p class="note">Clique sur une carte pour sa fiche complète, ou sur un titre de colonne pour trier.</p>` : empty('Aucune carte ne correspond.')}</div>
    <details class="card"><summary>Comment lire ce tableau</summary><ul class="help">
      <li><b>Puissance</b> : la note de la carte sur 100, calculée sur toutes les parties du groupe (50 = une carte neutre). C'est la même note que dans Cartes et Deckbuilding. <b>Pilier</b> et <b>À revoir</b> : seulement quand toute la fourchette de la note est au-dessus (ou au-dessous) de 50, c’est-à-dire quand l’écart ne peut plus venir du hasard. La fourchette est dans la colonne Fiabilité.</li>
      <li><b>Fiabilité</b> : ★ à partir de 5 parties, ★★ 15, ★★★ 30, ★★★★ 60, ★★★★★ 100. Moins il y a d'étoiles, plus la note peut encore bouger.</li>
      <li><b>Dans ce deck</b> : la même note, mais calculée seulement sur les parties de ce deck. Une carte peut être bonne en général et moins bonne ici (ou l’inverse), mais avec peu de parties l’écart vient le plus souvent du hasard. Le tracker la marque <b>Différente ici</b> seulement quand l’écart avec le reste du groupe est trop grand pour être du hasard (en tenant compte du nombre de cartes comparées) ; Pilier et À revoir suivent alors la note de ce deck. Sinon, ils suivent la note du groupe, plus fiable car calculée sur plus de parties.</li>
      <li><b>Main de départ · play / draw</b> : ton winrate quand la carte était dans ta main de départ (après les mulligans), selon que tu commençais (on the play) ou jouais en second (on the draw). Certaines cartes valent beaucoup plus d’un côté que de l’autre (accélération de mana on the play, pioche on the draw).</li><li><b>Piochée</b> : ton winrate quand elle est arrivée en main pendant la partie.</li>
      <li><b>Jouée quand vue</b> : part des parties où, après avoir vu la carte, tu l'as jouée ; le reste du temps, elle est restée dans ta main.</li>
      <li>Le tracker ne connaît pas ta liste : une carte compte comme présente entre la première et la dernière partie où tu l'as vue. L'écart vue / pas vue et le détail sont dans la fiche de chaque carte.</li></ul></details>
    <h3 class="sec">Ton commandant et ta liste</h3>${deckProfile(Gd, R, !!hero, 1)}`;
}

/* ---------- adversaires ---------- */
const END = { abandon: 'Abandon', temps: 'Temps écoulé', vie: 'Points de vie à 0', commandant: 'Dégâts de commandant', poison: 'Poison', pioche: 'Bibliothèque vide', autre: 'Autre', nul: 'Match nul' };
function oppRows(Gf) {
  const m = new Map(); const base = Gf.length ? Gf.filter(isW).length / Gf.length : 0;
  for (const g of Gf) for (const [n, r] of Object.entries(g.oppCards || {})) { if (r.p == null) continue; let o = m.get(n); if (!o) { o = { name: n, n: 0, w: 0, t: [], c: 0 }; m.set(n, o); } o.n++; if (isW(g)) o.w++; if (r.p != null) o.t.push(rnd(r.p)); o.c += r.c || 1; }
  return [...m.values()].map(o => ({ name: o.name, n: o.n, pct: Gf.length ? o.n / Gf.length : 0, wr: o.w / o.n, delta: o.w / o.n - base, t: avg(o.t), c: o.c }));
}
/* ---------- toutes les cartes : les tiennes et celles de tes adversaires ---------- */
const isDec = g => g.res === 'W' || g.res === 'L';
// partie express : abandon en 6 tours ou moins (3 par joueur) ; comptée dans les résultats, pas dans les stats de cartes
const express = g => (g.turns || 0) <= 6 && (g.end === 'abandon' || g.end === 'idle_forfeit');
const oppDeck = g => g.oppCmd || '';
const played = c => !!c && c.p != null;
const SRC = { b: 'mise en jeu sans être lancée', g: 'défaussée ou meulée', x: 'exilée', r: 'révélée', a: 'capacité activée depuis la main' };
const whoTag = sd => sd === 'me' ? '<span class="who me">toi</span>' : '<span class="who opp">autres</span>';
const advTag = '<span class="who opp">adv.</span>';
const deckLabel = d => d ? tailPips(d, cmdPips(d)) : 'Commandant inconnu';
const TY_OPT = [['nl', 'Tous sauf les terrains'], ['', 'Tous les types'], ...TY.map(([en, , pl]) => [en, pl]), ['?', 'Type inconnu']];
const COL_OPT = [['', 'Toutes les couleurs'], ['W', 'Blanc'], ['U', 'Bleu'], ['B', 'Noir'], ['R', 'Rouge'], ['G', 'Vert'], ['M', 'Multicolores'], ['C', 'Incolores'], ['L', 'Terrains']];
const typeOf = name => { const s = String((CINFO.get(name) || [])[2] || ''); const t = TY.find(([en]) => new RegExp('\\b' + en + '\\b').test(s)); return t || null; };
function cmdNames(Gf) { const s = new Set(); for (const g of Gf) for (const x of [g.myCmd, g.oppCmd]) for (const c of String(x || '').split(' + ')) if (c) s.add(c); return s; }
/* force des commandants : modèle de Bradley-Terry (le principe du classement Elo).
   Chaque partie décidée oppose deux commandants ; la force de chacun est ajustée pour expliquer tous les résultats à la fois,
   donc battre un deck fort compte plus que battre un deck faible. Un rappel vers la moyenne (lam) garde près de 50 %
   les commandants vus peu de fois. Force affichée = chances de battre un commandant moyen de ces parties. */
const sigm = x => 1 / (1 + Math.exp(-x));
const KCARD = 30; // parties fictives « sans effet » ajoutées au score d'une carte : une carte change le résultat de quelques points au plus, il faut beaucoup de parties pour s'éloigner de 0
function cmdRatings(Gf) {
  const R = new Map(), games = [], lam = 3;
  const ent = k => { let o = R.get(k); if (!o) { o = { name: k, r: 0, se: 1 / Math.sqrt(lam), n: 0, w: 0, nd: 0, me: 0, opp: 0, pilots: new Map() }; R.set(k, o); } return o; };
  for (const g of Gf) {
    const a = g.myCmd, b = g.oppCmd;
    if (a) { const o = ent(a); o.n++; if (g.mine) o.me++; else { o.opp++; if (g.meName) o.pilots.set(g.meName, (o.pilots.get(g.meName) || 0) + 1); } if (isDec(g)) { o.nd++; if (g.res === 'W') o.w++; } }
    if (b) { const o = ent(b); o.n++; o.opp++; if (isDec(g)) { o.nd++; if (g.res === 'L') o.w++; } if (g.opp) o.pilots.set(g.opp, (o.pilots.get(g.opp) || 0) + 1); }
    if (a && b && a !== b && isDec(g)) games.push(g.res === 'W' ? [a, b] : [b, a]);
  }
  for (let it = 0; it < 200; it++) {
    const gr = new Map(), h = new Map();
    for (const [k, o] of R) { gr.set(k, -lam * o.r); h.set(k, lam); }
    for (const [wn, ls] of games) { const p = sigm(R.get(wn).r - R.get(ls).r), q = 1 - p; gr.set(wn, gr.get(wn) + q); gr.set(ls, gr.get(ls) - q); h.set(wn, h.get(wn) + p * q); h.set(ls, h.get(ls) + p * q); }
    let mx = 0;
    for (const [k, o] of R) { const d = Math.max(-1, Math.min(1, gr.get(k) / h.get(k))); o.r += d; o.se = 1 / Math.sqrt(h.get(k)); mx = Math.max(mx, Math.abs(d)); }
    if (mx < 1e-7) break;
  }
  // classés : au moins 3 parties décidées ; les autres suivent, sans rang
  const byR = (a, b) => b.r - a.r || b.nd - a.nd;
  const ranked = [...R.values()].filter(o => o.nd >= 3).sort(byR), rest = [...R.values()].filter(o => o.nd && o.nd < 3).sort(byR);
  for (const o of R.values()) { o.rank = null; o.force = sigm(o.r); o.lo = sigm(o.r - 1.96 * o.se); o.hi = sigm(o.r + 1.96 * o.se); }
  ranked.forEach((o, i) => { o.rank = i + 1; });
  R.order = [...ranked, ...rest]; R.ranked = ranked.length;
  return R;
}
const forceBar = o => o ? `<div class="wr" title="Force estimée ${pc(o.force)} ; marge d'incertitude : ${pc(o.lo)} à ${pc(o.hi)}"><span class="mid"></span><i style="left:${(o.lo * 100).toFixed(1)}%;width:${((o.hi - o.lo) * 100).toFixed(1)}%"></i><b style="left:${(o.force * 100).toFixed(1)}%"></b></div>` : '';
const forceHead = () => `<span class="sc" title="Point : force estimée. Bande : marge d'incertitude à 95 %."><i>0</i><i>50 %</i><i>100 %</i></span>`;
const rankTxt = (R, k) => { const o = R && R.get(k); if (!o || !o.nd) return ''; return o.rank ? `Force estimée : <b>${pc(o.force)}</b>, ${o.rank === 1 ? '1er' : o.rank + 'e'} sur ${R.ranked} commandants classés.` : `Force estimée : <b>${pc(o.force)}</b>, pas encore classé (moins de 3 parties).`; };
// winrate habituel de chaque deck, des deux côtés, dans les parties filtrées : le point de comparaison de chaque carte
function deckBase(Gf) {
  const b = new Map(), add = (k, win) => { const o = b.get(k) || { w: 0, n: 0 }; o.n++; if (win) o.w++; b.set(k, o); };
  for (const g of Gf) if (isDec(g)) { add(g.deck, g.res === 'W'); add(oppDeck(g), g.res === 'L'); }
  return b;
}
// chances de victoire de chaque camp avant la partie, d'après la force des deux commandants (sinon le winrate habituel du deck)
const expWin = (R, base) => (g, sd) => {
  const a = g.myCmd && R.get(g.myCmd), b = g.oppCmd && R.get(g.oppCmd);
  if (a && b && g.myCmd !== g.oppCmd) { const p = sigm(a.r - b.r); return sd === 'me' ? p : 1 - p; }
  const bb = base.get(sd === 'me' ? g.deck : oppDeck(g)); return bb && bb.n ? bb.w / bb.n : 0.5;
};
// une ligne par carte : chaque partie où un joueur la joue compte une fois pour ce joueur
function cardStats(Gf, side, R) {
  R = R || cmdRatings(Gf);
  const base = deckBase(Gf), N = Gf.length, cmds = cmdNames(Gf), m = new Map();
  const pSide = expWin(R, base);
  const get = n => { let r = m.get(n); if (!r) { r = { name: n, n: 0, me: 0, opp: 0, pg: new Set(), nd: 0, w: 0, e: 0, ev: 0, t: [], casts: 0, x: 0, k: 0, decks: new Map(), seen: 0, src: {} }; m.set(n, r); } return r; };
  for (const g of Gf) {
    if (express(g)) continue;
    for (const sd of ['me', 'opp']) {
      // rôle : « me » = toi ; « opp » = tout autre joueur (tes adversaires, et les deux joueurs des parties de tes amis)
      const role = g.mine && sd === 'me' ? 'me' : 'opp';
      if (side !== 'all' && role !== side) continue;
      const dk = sd === 'me' ? g.deck : oppDeck(g), win = sd === 'me' ? g.res === 'W' : g.res === 'L', pe = isDec(g) ? pSide(g, sd) : null;
      for (const [n, c] of Object.entries((sd === 'me' ? g.cards : g.oppCards) || {})) {
        if (!played(c)) { if (sd === 'opp' && c && (c.v != null || c.o)) { const r = get(n); r.seen++; if (c.s) r.src[c.s] = (r.src[c.s] || 0) + 1; } continue; }
        const r = get(n), tr = rnd(c.p);
        r.n++; r[role]++; r.pg.add(g.key);
        if (isDec(g)) { r.nd++; if (win) r.w++; r.e += pe; r.ev += pe * (1 - pe); }
        if (tr != null) r.t.push(tr);
        r.casts += c.c || 1; r.x += c.x || 0; r.k += c.k || 0;
        const key = role + '|' + dk; let d = r.decks.get(key);
        if (!d) { d = { side: role, deck: dk, n: 0, nd: 0, w: 0, t: [] }; r.decks.set(key, d); }
        d.n++; if (isDec(g)) { d.nd++; if (win) d.w++; } if (tr != null) d.t.push(tr);
      }
    }
  }
  return [...m.values()].map(r => {
    const i = CINFO.get(r.name) || [], z = r.ev > 0 ? (r.w - r.e) / Math.sqrt(r.ev) : null;
    return Object.assign(r, { land: i[1] === 1, types: i[2] || '', cmd: cmds.has(r.name), cls: ccls(r.name), pct: N ? r.pg.size / N : null, wr: r.nd ? r.w / r.nd : null, exp: r.nd ? r.e / r.nd : null, delta: r.nd ? (r.w - r.e) / r.nd : null, score: r.nd ? (r.w - r.e) / (r.nd + KCARD) : null, p: z == null ? null : 1 - erf(Math.abs(z) / Math.SQRT2), tavg: avg(r.t), cpg: r.n ? r.casts / r.n : null });
  });
}
/* ---------- les cartes vues : main de départ, pioche, jouées ou restées en main ----------
   Les replays ne montrent que la main du joueur qui a importé la partie (la main adverse arrive sous forme de cartes
   cachées) : on compte les mains connues, les tiennes et celles de tes amis du groupe. Une partie entre deux membres
   du groupe donne les deux mains. */
const seenC = c => !!c && (c.o === 1 || c.o === true || c.d != null || c.p != null);
function handSides(Gf, side, R) {
  const pe = expWin(R || cmdRatings(Gf), deckBase(Gf)), out = [];
  const add = (g, sd, mine, cards) => {
    const role = mine ? 'me' : 'opp';
    if (side !== 'all' && role !== side) return;
    const me = sd === 'me', deck = me ? g.deck : oppDeck(g), dec = isDec(g);
    out.push({ g, role, deck, dec, win: me ? g.res === 'W' : g.res === 'L', pe: dec ? pe(g, sd) : null, cards, t: g._t || 0, play: me ? g.play : g.play === 'play' ? 'draw' : g.play === 'draw' ? 'play' : '',
      pk: (mine ? '\u0001' : normName(me ? g.meName : g.opp)) + '|' + deck });
  };
  const known = cards => !!cards && Object.values(cards).some(c => c && (c.o || c.d != null));
  for (const g of Gf) {
    if (express(g)) continue;
    const kn = g.flipped ? 'opp' : 'me', cards = kn === 'me' ? g.cards : g.oppCards;
    if (known(cards)) add(g, kn, g.mine !== false && kn === 'me', cards);
    for (const t of g._tw || []) if (known(t.g.cards)) add(t.g, 'me', t.mine, t.g.cards);
  }
  return out;
}
// une ligne par carte vue. « Pas vue » : les parties du même joueur avec le même deck, entre la première et la dernière
// où il a vu la carte, sans qu'elle passe par sa main (la liste du deck n'est pas connue : c'est la fenêtre où elle y était)
function handStats(sides) {
  const by = new Map(), m = new Map(), cmds = new Set();
  for (const s of sides) {
    let l = by.get(s.pk); if (!l) by.set(s.pk, l = []); l.push(s);
    for (const x of [s.g.myCmd, s.g.oppCmd]) for (const c of String(x || '').split(' + ')) if (c) cmds.add(c);
  }
  const z0 = () => ({ n: 0, nd: 0, w: 0 }), inc = (o, s) => { o.n++; if (s.dec) { o.nd++; if (s.win) o.w++; } };
  const get = n => { let r = m.get(n); if (!r) m.set(n, r = { name: n, dg: 0, me: 0, opp: 0, seen: z0(), oh: z0(), ohP: z0(), ohD: z0(), gd: z0(), pl: z0(), ns: z0(), e: 0, ev: 0, dead: 0, td: [], tp: [], decks: new Set() }); return r; };
  for (const l of by.values()) {
    l.sort((a, b) => a.t - b.t);
    const first = new Map(), last = new Map();
    l.forEach((s, i) => { for (const [n, c] of Object.entries(s.cards)) if (seenC(c)) { if (!first.has(n)) first.set(n, i); last.set(n, i); } });
    for (const [n, i0] of first) {
      const r = get(n), i1 = last.get(n);
      r.decks.add(l[i0].deck);
      for (let i = i0; i <= i1; i++) {
        const s = l[i], c = s.cards[n];
        r.dg++;
        if (!seenC(c)) { inc(r.ns, s); continue; }
        inc(r.seen, s); r[s.role]++;
        if (s.dec) { r.e += s.pe; r.ev += s.pe * (1 - s.pe); }
        if (c.o) { inc(r.oh, s); if (s.play === 'play') inc(r.ohP, s); else if (s.play === 'draw') inc(r.ohD, s); } else if (c.d != null) inc(r.gd, s);
        if (c.d != null) r.td.push(rnd(c.d));
        if (c.p != null) { inc(r.pl, s); r.tp.push(rnd(c.p)); } else r.dead++;
      }
    }
  }
  const rate = o => o.nd ? o.w / o.nd : null;
  return [...m.values()].map(r => {
    const i = CINFO.get(r.name) || [], z = r.ev > 0 ? (r.seen.w - r.e) / Math.sqrt(r.ev) : null, hwr = rate(r.seen), nwr = rate(r.ns);
    return Object.assign(r, { land: i[1] === 1, types: i[2] || '', cmd: cmds.has(r.name), cls: ccls(r.name),
      hn: r.seen.n, hwr, hexp: r.seen.nd ? r.e / r.seen.nd : null, hs: r.seen.nd ? (r.seen.w - r.e) / (r.seen.nd + KCARD) : null, hp: z == null ? null : 1 - erf(Math.abs(z) / Math.SQRT2),
      on: r.oh.n, owr: rate(r.oh), gn: r.gd.n, gwr: rate(r.gd), pn: r.pl.n, pwr: rate(r.pl), nn: r.ns.n, nwr,
      iwd: hwr != null && nwr != null ? hwr - nwr : null, ip: pval(r.seen.w, r.seen.nd, r.ns.w, r.ns.nd),
      cast: r.seen.n ? r.pl.n / r.seen.n : null, deadR: r.seen.n ? r.dead / r.seen.n : null, seenPct: r.dg ? r.seen.n / r.dg : null, tdv: avg(r.td), tpv: avg(r.tp) });
  });
}
// en bref, côté mains : meilleur départ, meilleure pioche, plus gros écart, carte la plus souvent bloquée en main
function handTiles(H, RMIN) {
  const sp = H.filter(r => !r.land && !r.cmd), out = [], best = (l, f) => l.slice().sort(f)[0];
  const nm = r => `<strong>${esc(r.name)}</strong>${glue(costPips(r.name), '')}`;
  const oh = best(sp.filter(r => r.oh.nd >= RMIN), (a, b) => b.owr - a.owr || b.oh.nd - a.oh.nd || a.name.localeCompare(b.name));
  if (oh) out.push({ f: pc(oh.owr), t: `de victoires avec ${nm(oh)} en main de départ (${plural(oh.oh.nd, 'partie')}) : le meilleur départ.` });
  const gd = best(sp.filter(r => r.gd.nd >= RMIN), (a, b) => b.gwr - a.gwr || b.gd.nd - a.gd.nd || a.name.localeCompare(b.name));
  if (gd) out.push({ f: pc(gd.gwr), t: `de victoires quand ${nm(gd)} est piochée en cours de partie (${plural(gd.gd.nd, 'partie')}) : la meilleure pioche.` });
  const iw = best(sp.filter(r => r.seen.nd >= RMIN && r.ns.nd >= RMIN && r.iwd > 0), (a, b) => b.iwd - a.iwd || a.name.localeCompare(b.name));
  if (iw) out.push({ f: pts(iw.iwd), t: `de winrate quand ${nm(iw)} est vue, par rapport aux parties où elle reste dans le deck : le plus gros écart.${sig(iw.ip)}` });
  const dd = best(sp.filter(r => r.seen.n >= RMIN && r.deadR > 0), (a, b) => b.deadR - a.deadR || b.seen.n - a.seen.n || a.name.localeCompare(b.name));
  if (dd) out.push({ f: pc(dd.deadR), t: `des parties où ${nm(dd)} est vue, elle reste en main sans être jouée : la carte la plus souvent bloquée.` });
  return out;
}
function cardTiles(all, Gf) {
  const N = Gf.length, Nm = Gf.filter(g => g.mine).length, sp = all.filter(r => r.n && !r.land && !r.cmd), out = [];
  const best = (l, f) => l.slice().sort(f)[0];
  const nm = r => `<strong>${esc(r.name)}</strong>${glue(costPips(r.name), ',')}`;
  const top = best(sp, (a, b) => b.pg.size - a.pg.size || a.name.localeCompare(b.name));
  if (top) out.push({ f: pc(top.pg.size / N), t: `${Nm < N ? 'des parties du groupe' : 'de tes parties'} voient jouer ${nm(top)} la carte la plus jouée.` });
  const me = Nm ? best(sp.filter(r => r.me), (a, b) => b.me - a.me || a.name.localeCompare(b.name)) : null;
  if (me && me !== top) out.push({ f: pc(me.me / Nm), t: `de tes parties te voient jouer ${nm(me)} ta carte la plus jouée.` });
  const nDk = r => new Set([...r.decks.values()].map(d => d.deck)).size;
  const spread = best(sp.filter(r => nDk(r) >= 2), (a, b) => nDk(b) - nDk(a) || b.n - a.n);
  if (spread) out.push({ f: plural(nDk(spread), 'deck'), t: `différents jouent ${nm(spread)} la carte la plus répandue${spread.me && spread.opp ? ', chez toi comme chez les autres' : ''}.` });
  const dm = best(all.filter(r => r.x > 0), (a, b) => b.x - a.x);
  if (dm) out.push({ f: dm.x + ' dégâts', t: `infligés par ${nm(dm)} la carte qui fait le plus mal (${plural(dm.n, 'partie')}).` });
  return out;
}
// une carte jamais jouée dans les parties choisies (seulement vue en main)
// un winrate avec, en petit, le nombre de parties sur lequel il porte
const wrN = (v, n) => v == null ? '–' : `${pc(v)} <small>sur ${n}</small>`;
// petit diagramme d'un winrate : barre de 0 à 100 %, trait à 50 %, verte au-dessus, rouge en dessous, pâle sous 5 parties
const wrB = (v, n, hideN) => v == null ? '–' : `<span class="wb" title="${pc(v)} sur ${plural(n, 'partie')}"><span class="wbt">${pc(v)}${hideN ? '' : ` <small>sur ${n}</small>`}</span><span class="wbb${n < 5 ? ' few' : ''}" aria-hidden="true"><i class="${v < 0.5 ? 'l' : 'w'}" style="width:${Math.max(2, v * 100).toFixed(1)}%"></i></span></span>`;
// petit diagramme d'une part (sans notion de victoire)
const prB = v => v == null || !isFinite(v) ? '–' : `<span class="wb"><span class="wbt">${pc(v)}</span><span class="wbb pr" aria-hidden="true"><i style="width:${Math.max(2, v * 100).toFixed(1)}%"></i></span></span>`;
const stubRow = name => ({ name, n: 0, me: 0, opp: 0, pg: new Set(), nd: 0, w: 0, e: 0, t: [], casts: 0, x: 0, k: 0, decks: new Map(), seen: 0, src: {} });
function cardFiche(r, Gf, pic, h) {
  const i = CINFO.get(r.name) || [], N = Gf.length, ty = typeFr(i[2]);
  const decks = [...r.decks.values()].sort((a, b) => b.n - a.n || a.deck.localeCompare(b.deck));
  const f = [];
  const pw = cardPower(r.n ? r : null, h);
  if (pw) f.push(`<div class="pwl">${pwB(pw, 1)}<div><b>Puissance ${pwWord(pw.note)}</b> ${stars(pw.stars, pw.rel)}<br><small>${[pw.a ? `jouée : ${pts(pw.a[0])} sur ${plural(pw.a[1], 'partie')}` : '', pw.b ? `vue en main : ${pts(pw.b[0])} sur ${plural(pw.b[1], 'partie')}` : ''].filter(Boolean).join(' · ')}${pw.stars < 5 ? `<br>Encore ${plural(STAR_T[pw.stars] - pw.rel, 'partie')} pour ${starsTxt(pw.stars + 1)}` : ''}</small></div></div>`);
  f.push(`<p class="ff">${ty ? esc(ty) : 'Type inconnu'}${i[3] ? ` · ${costPips(r.name)}` : ''}${typeof i[0] === 'number' && !r.land ? ` · valeur de mana ${i[0]}` : ''}</p>`);
  const Gm = Gf.filter(g => g.mine), grp = Gm.length < N;
  if (r.n) f.push(`<p>Jouée dans <b>${r.pg.size}</b> ${grp ? 'des' : 'de tes'} ${plural(N, 'partie')}${grp ? ' du groupe' : ''} (${pc(r.pct)})${r.me && r.opp ? ` : ${plural(r.me, 'fois', 'fois')} par toi, ${plural(r.opp, 'fois', 'fois')} par ${grp ? 'les autres joueurs' : 'tes adversaires'}` : r.me ? ', toujours par toi' : grp ? '' : ', toujours par tes adversaires'}.</p>`);
  else f.push(`<p>Jamais lancée dans ${grp ? 'les parties du groupe' : 'tes parties'} retenues par les filtres${h && h.seen.n ? `, mais vue en main dans <b>${plural(h.seen.n, 'partie')}</b> (détail plus bas)` : ''}.</p>`);
  if (r.nd) f.push(`<p>Qui la joue gagne <b>${pc(r.wr)}</b> des parties (${plural(r.nd, 'partie')}). Score : <b>${pts(r.score)}</b>${sig(r.p)}, par rapport à ce que laissaient prévoir les commandants.</p>`);
  if (r.tavg != null) f.push(`<p>Jouée en moyenne au <b>tour ${f1(r.tavg)}</b>${r.cpg > 1.05 ? `, ${f1(r.cpg)} fois par partie` : ''}.</p>`);
  // effet sur tes parties, de chaque côté
  const vsD = new Set(decks.filter(d => d.side === 'opp').map(d => d.deck)), myD = new Set(decks.filter(d => d.side === 'me').map(d => d.deck));
  if (vsD.size) {
    const pool = Gm.filter(g => isDec(g) && vsD.has(oppDeck(g))), has = g => played((g.oppCards || {})[r.name]);
    const a = wl(pool.filter(has)), b = wl(pool.filter(g => !has(g)));
    if (a.n) f.push(`<p>${advTag} Quand un adversaire la joue, tu gagnes <b>${pc(a.w / a.n)}</b> (${plural(a.n, 'partie')})${b.n ? `, contre ${pc(b.w / b.n)} face aux mêmes decks quand elle n'est pas jouée (${plural(b.n, 'partie')})` : ''}.${sig(pval(a.w, a.n, b.w, b.n))}</p>`);
  }
  if (myD.size) {
    const pool = Gm.filter(g => isDec(g) && myD.has(g.deck)), has = g => played((g.cards || {})[r.name]);
    const a = wl(pool.filter(has)), b = wl(pool.filter(g => !has(g)));
    if (a.n) f.push(`<p>${whoTag('me')} Quand tu la joues, tu gagnes <b>${pc(a.w / a.n)}</b> (${plural(a.n, 'partie')})${b.n ? `, contre ${pc(b.w / b.n)} avec le même deck sans elle` : ''}.${sig(pval(a.w, a.n, b.w, b.n))}</p>`);
  }
  const dt = !decks.length ? '' : `<h4>Qui la joue</h4><div class="scroll"><table class="mini-t"><thead><tr><th>Deck</th><th class="n">Parties</th><th class="n">Gagne</th><th class="n">Tour</th></tr></thead><tbody>${decks.slice(0, 8).map(d => `<tr><td>${d.side === 'me' ? whoTag('me') : ''}${deckLabel(d.deck)}</td><td class="n">${d.n}</td><td class="n">${wrB(d.nd ? d.w / d.nd : null, d.nd, 1)}</td><td class="n">${d.t.length ? 'T' + f1(avg(d.t)) : '–'}</td></tr>`).join('')}</tbody></table></div>${decks.length > 8 ? `<p class="note">Et ${plural(decks.length - 8, 'autre deck', 'autres decks')}.</p>` : ''}`;
  // quand elle passe par la main (mains connues : celles des joueurs qui importent leurs parties)
  let hb = '';
  if (h && h.seen.n) {
    const hr = (t, o) => `<tr><td>${t}</td><td class="n">${o.n}</td><td class="n">${wrB(o.nd ? o.w / o.nd : null, o.nd, 1)}</td></tr>`;
    const ln = [h.iwd != null ? `écart vue / pas vue : <b>${pts(h.iwd)}</b>${sig(h.ip)}` : '', h.cast != null ? `jouée dans ${pc(h.cast)} des parties où elle est vue` : '', ''].filter(Boolean).join(' ; ');
    hb = `<h4 title="Les replays cachent la main adverse : ces chiffres viennent des mains des joueurs qui importent leurs parties.">Quand elle passe par la main</h4><p class="note">Seulement les mains connues : les tiennes et celles de tes amis. Les replays cachent la main de tes adversaires, donc leurs parties ne comptent pas ici.</p><div class="scroll"><table class="mini-t"><thead><tr><th><span class="sr-only">Situation</span></th><th class="n">Parties</th><th class="n">Gagne</th></tr></thead><tbody>${hr('Vue', h.seen)}${hr('En main de départ', h.oh)}${h.ohP.n ? hr('… on the play', h.ohP) : ''}${h.ohD.n ? hr('… on the draw', h.ohD) : ''}${hr('Piochée', h.gd)}${hr('Jouée', h.pl)}${h.ns.n ? hr('Pas vue (même deck)', h.ns) : ''}</tbody></table></div>${ln ? `<p class="note">${ln.charAt(0).toUpperCase() + ln.slice(1)}.</p>` : ''}`;
  }
  const im = pic ? cardPic(r.name) : '';
  return `<div class="fiche${im ? ' wp' : ''}">${im ? `<div class="fpic">${im}</div>` : ''}<div>${f.join('')}</div><div>${dt || hb}</div><div>${dt ? hb : ''}</div></div>`;
}
// note de puissance d'une carte : victoires en plus ou en moins par rapport à ce que laissaient prévoir les commandants,
// quand elle est jouée (tous les joueurs) et quand elle est vue en main (mains connues), moyenne pondérée par les parties,
// chacune « freinée » par KCARD parties neutres. Note = 50 + 2 × (victoires en plus pour 100 parties), bornée à 0-100.
function cardPower(P, h) {
  const a = P && P.nd && P.score != null ? [P.score, P.nd] : null;
  const b = h && h.seen && h.seen.nd && h.hs != null ? [h.hs, h.seen.nd] : null;
  if (!a && !b) return null;
  const n = (a ? a[1] : 0) + (b ? b[1] : 0), v = ((a ? a[0] * a[1] : 0) + (b ? b[0] * b[1] : 0)) / n;
  const rel = Math.max(a ? a[1] : 0, b ? b[1] : 0);
  // marge due au hasard : écart type de chaque score (les deux portent en grande partie sur les mêmes parties, on garde le plus large)
  const sa = a ? Math.sqrt(P.ev || 0) / (a[1] + KCARD) : 0, sb = b ? Math.sqrt(h.ev || 0) / (b[1] + KCARD) : 0, se = Math.max(sa, sb, 0.25 / (rel + KCARD));
  const nt = x => Math.max(0, Math.min(100, Math.round(50 + 200 * x))), lo = nt(v - 1.96 * se), hi = nt(v + 1.96 * se);
  // sure : 1 = au-dessus de 50 même en tenant compte du hasard, -1 = au-dessous, 0 = on ne peut pas encore conclure
  return { v, se, note: nt(v), lo, hi, sure: lo > 50 ? 1 : hi < 50 ? -1 : 0, rel, stars: STAR_T.filter(t => rel >= t).length, a, b };
}
const rangeTxt = o => o ? `probablement entre ${o.lo} et ${o.hi}` : '';
const sureWord = o => !o ? '' : o.sure > 0 ? 'au-dessus de la moyenne, c’est établi' : o.sure < 0 ? 'au-dessous de la moyenne, c’est établi' : 'pas encore de conclusion : l’écart peut venir du hasard';
const STAR_T = [5, 15, 30, 60, 100]; // parties pour 1 à 5 étoiles
const starsTxt = k => '★'.repeat(k) + '☆'.repeat(5 - k);
const stars = (k, n) => `<span class="stars" title="Fiabilité : ${plural(n, 'partie')}${k === 5 ? ', beaucoup de parties, mais une carte peut encore bouger de ±15' : k >= 3 ? ', un indice, pas une preuve' : ', trop peu pour conclure'}" aria-label="Fiabilité ${k} sur 5">${starsTxt(k)}</span>`;
const pwB = (o, big) => !o ? '–' : `<span class="wb pwc${big ? ' big' : ''}${o.sure ? '' : ' unsure'}" title="Note ${o.note}/100, ${rangeTxt(o)} : ${sureWord(o)}"><span class="wbt"><b>${o.note}</b><small>/100</small></span><span class="wbb${o.stars < 3 ? ' few' : ''}" aria-hidden="true"><i class="${o.note < 50 ? 'l' : 'w'}" style="width:${Math.max(2, o.note).toFixed(1)}%"></i></span></span>`;
const pwWord = n => n >= 70 ? 'très forte' : n >= 58 ? 'forte' : n > 42 ? 'neutre' : n > 30 ? 'faible' : 'très faible';
function vCards() {
  const Gf = RF(); // tout le groupe : le filtre « Ton deck » ne s'applique qu'à tes onglets personnels
  if (!Gf.length) return noData();
  const N = Gf.length, R = cmdRatings(RF()), all = cardStats(Gf, 'all', R), side = S.side, grp = Gf.some(g => !g.mine);
  const base = side === 'all' ? all : cardStats(Gf, side, R);
  // mains connues (les tiennes et celles de tes amis) : vue, main de départ, piochée, jouée, pas vue
  const sides = handSides(Gf, side, R), H = handStats(sides), Hby = new Map(H.map(r => [r.name, r])), Pby = new Map(base.map(r => [r.name, r]));
  const nMe = all.filter(r => r.me).length, nOpp = all.filter(r => r.opp).length, nAll = all.filter(r => r.n).length;
  const tyRe = S.kType && S.kType !== '?' && S.kType !== 'nl' ? new RegExp('\\b' + S.kType + '\\b') : null;
  const tyOk = r => !S.kType || (S.kType === 'nl' ? !r.land : tyRe ? tyRe.test(r.types) : !r.types);
  const verdict = (P, h) => {
    // avec peu de parties, ces écarts viennent surtout du hasard : il faut 30 parties avec et 30 sans, et un écart net
    if (!h || h.seen.nd < 30 || h.ns.nd < 30 || h.cmd || h.land || !(h.ip != null && h.ip < 0.05)) return ['', 0];
    if (h.iwd != null && h.ns.nd >= 3 && h.iwd <= -0.08) return ['à surveiller', 1];
    if (h.pwr != null && h.hwr != null && h.pwr - h.hwr >= 0.12 && h.cast < 0.75) return ['forte mais lente', 2];
    if (h.iwd != null && h.ns.nd >= 3 && h.iwd >= 0.05 && h.cast >= 0.75) return ['fiable', 3];
    return ['', 0];
  };
  // une ligne par carte : jouée (tous les joueurs) et vue (mains connues) réunies dans la note
  const names = new Set([...base.filter(r => r.n).map(r => r.name), ...H.map(r => r.name)]);
  const merged = [...names].map(n => {
    const P = Pby.get(n), h = Hby.get(n), [vt, vk] = verdict(P, h), o = P || h, pw = cardPower(P, h);
    return { name: n, P, h, pw, types: o.types, land: o.land, cls: o.cls, cmd: o.cmd, me: P ? P.me : 0, opp: P ? P.opp : 0, n: P ? P.n : 0, hn: h ? h.hn : 0,
      pwv: pw ? pw.note : null, rel: pw ? pw.rel : 0, vt, vk };
  });
  const shown = merged.filter(r => tyOk(r) && (!S.kCol || r.cls === S.kCol));
  // classement : au moins RMIN parties (jouée ou vue), hors commandants (classés à part)
  const RMIN = Math.max(3, S.kMin);
  const ranked = shown.filter(r => r.pw && r.rel >= RMIN && !r.cmd).sort((a, b) => b.pwv - a.pwv || b.pw.v - a.pw.v || b.rel - a.rel);
  const top = ranked[0], who = side === 'me' ? 'Ta carte' : side === 'opp' ? (grp ? 'La carte des autres joueurs' : 'La carte adverse') : 'La carte';
  const why = r => { const P = r.P, h = r.h; return [P && P.nd ? `jouée : gagne ${P.w} sur ${P.nd} (${pc(P.wr)}), attendu ${pc(P.exp)}` : '', h && h.seen.nd ? `en main : gagne ${h.seen.w} sur ${h.seen.nd} (${pc(h.hwr)}), attendu ${pc(h.hexp)}` : ''].filter(Boolean).join(' · '); };
  let h = top ? vhead(`${who} la plus puissante : ${tailPips(top.name, costPips(top.name))}`, `Note de puissance <b>${top.pwv}/100</b> ${stars(top.pw.stars, top.rel)} (50 = une carte neutre). ${(w => w.charAt(0).toUpperCase() + w.slice(1))(why(top))}. ${plural(ranked.length, 'carte classée', 'cartes classées')} (au moins ${RMIN} parties) sur ${nAll} cartes jouées dans ${grpTxt(Gf, N)}${nMe ? ` : ${nMe} par toi, ${nOpp} par ${grp ? 'les autres joueurs' : 'tes adversaires'}` : ''}.`, heroPic(top.name))
    : vhead(grp ? 'Les cartes du groupe' : 'Les cartes de tes parties', `Il faut des cartes jouées ou vues dans au moins ${RMIN} parties pour les classer. ${plural(nAll, 'carte différente a', 'cartes différentes ont')} été jouées pour l'instant.`);
  const opt = (list, cur) => list.map(([v, t]) => `<option value="${esc(v)}"${String(v) === String(cur) ? ' selected' : ''}>${esc(t)}</option>`).join('');
  const kp = (on, lab, id, list, cur) => `<label class="pill${on ? ' on' : ''}"><span>${lab}</span><select id="${id}">${opt(list, cur)}</select></label>`;
  h += `<div class="ktools" role="group" aria-label="Choix des cartes à classer">
    ${kp(side !== 'all', 'Joueur', 'k-side', [['all', 'Tous les joueurs'], ['me', 'Toi'], ['opp', grp ? 'Les autres joueurs' : 'Tes adversaires']], side)}
    ${kp(S.kType !== 'nl', 'Type', 'k-type', TY_OPT, S.kType)}
    ${kp(!!S.kCol, 'Couleur', 'k-col', COL_OPT, S.kCol)}
    ${kp(S.kMin !== 1, 'Jouée ou vue au moins', 'k-min', [1, 2, 3, 5, 10].map(v => [v, plural(v, 'fois', 'fois')]), S.kMin)}
    <span class="note">Pour le classement et le tableau.</span></div>`;
  h += groupProgress(0);
  const tags = r => [r.me ? whoTag('me') + '×' + r.me : '', r.opp ? (grp ? whoTag('opp') : advTag) + '×' + r.opp : ''].filter(Boolean).join(' ');
  if (ranked.length) {
    const item = (r, i) => `<li data-cardpop="${esc(r.name)}" tabindex="0"><span class="rk">${i + 1}</span>${thumb(r.name)}<span class="rn">${tailPips(r.name, costPips(r.name))}<small>${tags(r)}${tags(r) ? ' · ' : ''}${pwWord(r.pwv)} ${stars(r.pw.stars, r.rel)}</small></span><span class="rs">${pwB(r.pw)}</span></li>`;
    const best = ranked.slice(0, 10), nw = Math.min(10, ranked.length - best.length), worst = nw > 0 ? ranked.slice(-nw).reverse() : [];
    h += `<h3 class="sec">Le classement des cartes</h3><div class="two"><div class="card"><h3>Les plus puissantes</h3><p class="note">Clique sur une carte pour sa fiche.</p><ol class="rank">${best.map(item).join('')}</ol></div>
      ${worst.length ? `<div class="card"><h3>Les moins puissantes</h3><p class="note">Avec elles, on gagne moins souvent que prévu.</p><ol class="rank">${worst.map((r, i) => item(r, ranked.length - 1 - i)).join('')}</ol></div>` : ''}</div>`;
  }
  const tiles = [...cardTiles(all, Gf), ...handTiles(H, RMIN)].slice(0, 6);
  if (tiles.length) h += `<h3 class="sec">En bref</h3><div class="ins">${tiles.map(x => `<div><b>${x.f}</b><p>${x.t}${x.s || ''}</p></div>`).join('')}</div>`;
  const q = S.kQ.trim().toLowerCase();
  const rows = shown.filter(r => Math.max(r.n, r.hn) >= Math.max(1, S.kMin) && (!q || r.name.toLowerCase().includes(q)));
  const st = S.ks, k = ['name', 'pwv', 'rel', 'vk'].includes(st.k) ? st.k : 'pwv', d = st.d;
  rows.sort((a, b) => (k === 'name' ? d * a.name.localeCompare(b.name) : d * ((a[k] ?? -1e9) - (b[k] ?? -1e9))) || b.rel - a.rel || a.name.localeCompare(b.name));
  const cols = [['name', 'Carte', ''], ['pwv', 'Puissance', 'n'], ['rel', 'Fiabilité', ''], ['vk', 'Verdict', '']];
  const th = cols.map(([key, t, c]) => `<th class="${c}" data-k="${key}" aria-sort="${k === key ? (d > 0 ? 'ascending' : 'descending') : 'none'}" tabindex="0">${t}${k === key ? (d > 0 ? ' ▲' : ' ▼') : ''}</th>`).join('');
  const lim = S.kAll ? rows.length : Math.min(rows.length, 150);
  const body = rows.slice(0, lim).map(r => {
    const open = S.openCard === r.name, ty = typeFr(r.types);
    const cells = `<td class="n">${pwB(r.pw)}</td><td>${r.pw ? `${stars(r.pw.stars, r.rel)}<small class="rel">${plural(r.rel, 'partie')} · entre ${r.pw.lo} et ${r.pw.hi}</small>` : '–'}</td><td>${r.vt ? `<span class="vd v${r.vk}">${r.vt}</span>` : ''}</td>`;
    const fiche = open ? cardFiche(r.P || stubRow(r.name), Gf, 1, r.h) : '';
    return `<tr class="pick${open ? ' on' : ''}" data-card="${esc(r.name)}" tabindex="0" aria-expanded="${open}"><td class="nm"><div class="nmw">${thumb(r.name)}<div><span class="cn">${tailPips(r.name, costPips(r.name))}</span>${r.cmd ? '<span class="tag">commandant</span>' : ''}${ty ? `<small class="ty">${esc(ty)}</small>` : ''}</div></div></td>${cells}</tr>${open ? `<tr class="fiche-r"><td class="fiche-c" colspan="${cols.length}" data-l="">${fiche}</td></tr>` : ''}`;
  }).join('');
  h += `<h3 class="sec">Toutes les cartes</h3><div class="card"><div class="ktools">${SRCH('k-q', S.kQ, 'Filtrer par nom')}</div>
    ${rows.length ? `<p class="note">${plural(rows.length, 'carte')}. Clique sur une carte pour voir le détail de sa note, ou sur un titre de colonne pour trier.</p><div class="scroll"><table class="stack sortable pwt" id="k-table"><thead><tr>${th}</tr></thead><tbody>${body}</tbody></table></div>${lim < rows.length ? `<p><button class="ghost" id="k-all">Afficher les ${rows.length} cartes</button></p>` : ''}` : empty('Aucune carte ne correspond.')}</div>`;
  h += `<details class="card" open><summary>Comment se calcule la note de puissance</summary><ul class="help">
      <li><b>L'idée</b> : on compte les victoires de plus (ou de moins) que prévu quand la carte est là. « Prévu » vient de la force des deux commandants (onglet Commandants) : une carte jouée par un deck fort n'est donc pas avantagée.</li>
      <li><b>La formule</b> : écart = (victoires − victoires attendues) ÷ (parties + 10), calculé quand la carte est <b>jouée</b> et quand elle est <b>vue en main</b>, puis réuni selon le nombre de parties. Note = 50 + 2 × écart (en victoires pour 100 parties).</li>
      <li><b>Lire la note</b> : 50 = neutre. 70 = environ 10 victoires de plus pour 100 parties. 30 = 10 de moins. Le « + 10 » rend la note prudente : avec peu de parties, elle reste près de 50.</li>
      <li><b>Fiabilité</b> : une étoile de plus à 5, 15, 30, 60 et 100 parties. Moins de ★★★ (30 parties) : simple indice, le hasard peut faire ±20 points. ★★★ et ★★★★ : repère les gros écarts. ★★★★★ (100 parties ou plus) : fiable à environ 10 points près.</li>
      <li><b>Verdict</b> (au moins 30 parties où elle est vue, 30 où elle ne l’est pas, et un écart net) : <b>fiable</b> = elle fait gagner et sort presque toujours ; <b>forte mais lente</b> = elle gagne quand elle sort, mais reste souvent bloquée en main ; <b>à surveiller</b> = on gagne moins quand on l'a en main que sans elle.</li>
      <li>Les replays cachent la main adverse : la partie « vue en main » ne compte que tes mains et celles de tes amis. Le détail (winrates, main de départ, piochée…) est dans la fiche de chaque carte.</li>
      <li>Les deux faces d’une carte double face comptent comme une seule carte, sous le nom de sa face avant.</li></ul></details>`;
  return h;
}

/* ---------- deckbuilding : la note de puissance de chaque carte d'un deck, et des suggestions ---------- */
// notes de puissance de toutes les cartes, sur toutes les parties du groupe
function powerMap() {
  const Gf = RF(), out = new Map(); if (!Gf.length) return out;
  const R = cmdRatings(Gf), P = new Map(cardStats(Gf, 'all', R).map(r => [r.name, r])), H = new Map(handStats(handSides(Gf, 'all', R)).map(r => [r.name, r]));
  for (const n of new Set([...P.keys(), ...H.keys()])) { const a = P.get(n), b = H.get(n), pw = cardPower(a && a.n ? a : null, b); if (pw) out.set(n, { name: n, pw, P: a, H: b, cmd: !!((a && a.cmd) || (b && b.cmd)) }); }
  return out;
}
// la note d'une carte dans UN deck (ses parties à lui seulement), comparée à sa note dans toutes les autres parties du groupe.
// « diff » = l'écart ne vient probablement pas du hasard (test de chaque carte, corrigé pour le nombre de cartes comparées :
// sur 60 cartes, 3 sortiraient « différentes » au seuil de 5 % par pur hasard).
function deckPower(games, PM) {
  const out = new Map(); if (!games || !games.length) return out;
  const Gf = RF(), R = cmdRatings(Gf), pe = expWin(R, deckBase(Gf)), P = new Map();
  const known = cards => !!cards && Object.values(cards).some(c => c && (c.o || c.d != null));
  const sides = [];
  for (const g of games) {
    if (express(g)) continue;
    const dec = isDec(g), p = dec ? pe(g, 'me') : null, win = g.res === 'W';
    for (const [n0, c] of Object.entries(g.cards || {})) {
      if (!played(c) || hiddenCard(n0)) continue;
      const n = canon(n0); let r = P.get(n); if (!r) P.set(n, r = { nd: 0, w: 0, e: 0, ev: 0 });
      if (dec) { r.nd++; if (win) r.w++; r.e += p; r.ev += p * (1 - p); }
    }
    if (known(g.cards)) sides.push({ g, role: 'me', deck: g.deck, dec, win, pe: p, cards: g.cards, t: g._t || 0, pk: 'd' });
  }
  for (const r of P.values()) r.score = r.nd ? (r.w - r.e) / (r.nd + KCARD) : null;
  const H = new Map(handStats(sides).map(h => [h.name, h]));
  const rows = [];
  for (const n of new Set([...P.keys(), ...H.keys()])) {
    const a = P.get(n), h = H.get(n), pin = cardPower(a && a.nd ? a : null, h);
    if (!pin) continue;
    // le reste du groupe = toutes les parties moins celles de ce deck
    const e = PM.get(n), ga = e && e.P, gh = e && e.H;
    const and = a ? a.nd : 0, hnd = h ? h.seen.nd : 0;
    const oa = ga && ga.nd - and > 0 ? { nd: ga.nd - and, ev: Math.max(0, ga.ev - (a ? a.ev : 0)), score: ((ga.w - (a ? a.w : 0)) - (ga.e - (a ? a.e : 0))) / (ga.nd - and + KCARD) } : null;
    const oh = gh && gh.seen.nd - hnd > 0 ? { seen: { nd: gh.seen.nd - hnd }, ev: Math.max(0, gh.ev - (h ? h.ev : 0)), hs: ((gh.seen.w - (h ? h.seen.w : 0)) - (gh.e - (h ? h.e : 0))) / (gh.seen.nd - hnd + KCARD) } : null;
    const pout = cardPower(oa, oh);
    let p = null;
    if (pout) { const z = (pin.v - pout.v) / Math.sqrt(pin.se * pin.se + pout.se * pout.se); p = 1 - erf(Math.abs(z) / Math.SQRT2); }
    const o = { pw: pin, out: pout, p, diff: false }; out.set(n, o); if (p != null) rows.push(o);
  }
  // Benjamini-Hochberg à 5 % sur les cartes du deck
  rows.sort((x, y) => x.p - y.p); let kmax = -1;
  rows.forEach((o, i) => { if (o.p <= 0.05 * (i + 1) / rows.length) kmax = i; });
  for (let i = 0; i <= kmax; i++) rows[i].diff = true;
  return out;
}
// la note qui compte pour un deck : celle du groupe, sauf si la carte se comporte nettement autrement dans ce deck
const deckPw = (gp, dp) => dp && dp.diff ? dp.pw : gp;
const dpCell = dp => !dp ? '<small>pas encore vue dans ce deck</small>' : `${pwB(dp.pw)}<small class="rel">${dp.out ? `${plural(dp.pw.rel, 'partie')} · entre ${dp.pw.lo} et ${dp.pw.hi}` : 'jouée seulement dans ce deck'}</small>${dp.diff ? `<span class="vd v2" title="Dans le reste du groupe : ${dp.out.note}/100 (entre ${dp.out.lo} et ${dp.out.hi}). L’écart est trop grand pour venir du hasard.">Différente ici</span>` : ''}`;
const tyClass = t => { t = String(t || ''); if (/\bLand\b/.test(t)) return 'Land'; const x = TY.find(([en]) => new RegExp('\\b' + en + '\\b').test(t)); return x ? x[0] : ''; };
const tyClassFr = c => (TY.find(x => x[0] === c) || [, ''])[1];
const cardCols = n => { const i = CINFO.get(n); return i && typeof i[4] === 'string' ? i[4].replace(/[^WUBRG]/g, '') : null; };
// les decks connus : pour chaque joueur et chaque commandant, les cartes vues dans ses replays
function deckSources() {
  const srcs = [{ key: '', name: 'Toi', G }];
  for (const [k, o] of S.others) if (o.set) srcs.push({ key: k || '/', name: o.set.me || (S.reg.get(k) || {}).name || 'Ami', G: o.set.G });
  const out = [];
  for (const s of srcs) {
    const by = new Map();
    for (const g of s.G) {
      if (g._out || !g.myCmd) continue;
      let d = by.get(g.myCmd); if (!d) by.set(g.myCmd, d = { id: s.key + '|' + g.myCmd, who: s.name, cmd: g.myCmd, n: 0, games: [], cards: new Set(g.myCmd.split(' + ')) });
      d.n++; d.games.push(g); for (const c of Object.keys(g.cards || {})) if (!hiddenCard(c)) d.cards.add(canon(c));
    }
    out.push(...[...by.values()].sort((a, b) => b.n - a.n));
  }
  return out;
}
// fiabilité des données d'un deck : pour chaque sort, la précision de sa note grandit comme la racine du nombre de parties,
// au maximum à 100 parties (★★★★★). 100 % = tous les sorts du deck notés sur au moins 100 parties.
function deckGauge(cards, cmds, PM) {
  const sp = cards.filter(n => !cmds.includes(n) && (CINFO.get(n) || [])[1] !== 1 && !(PM.get(n) || {}).cmd);
  if (!sp.length) return null;
  return Math.round(100 * sp.reduce((a, n) => { const e = PM.get(n); return a + (e ? Math.sqrt(Math.min(e.pw.rel, 100) / 100) : 0); }, 0) / sp.length);
}
// l'état des notes juste avant une synchro, pour montrer ensuite ce qui a changé
function saveSnap() {
  try {
    const old = loadSnap(); if (old && old.at && Date.now() - Date.parse(old.at) < 6 * 3600e3 && old.d) return;
    const d = {}; for (const g of GF()) { const o = d[g.deck] || (d[g.deck] = [0, 0]); if (isDec(g)) { o[0]++; if (g.res === 'W') o[1]++; } }
    const PM = powerMap(), notes = {}; for (const [n, e] of PM) notes[n] = [e.pw.note, e.pw.rel];
    const g = {}; for (const d of deckSources()) g[d.id] = deckGauge([...d.cards], d.cmd.split(' + '), PM);
    localStorage.setItem('estk-snap', JSON.stringify({ at: new Date().toISOString(), games: POOL.filter(x => !x._px).length, notes, g, d }));
  } catch { }
}
const loadSnap = () => { try { return JSON.parse(localStorage.getItem('estk-snap') || 'null'); } catch { return null; } };
// une liste collée (Moxfield, Archidekt, endstep…) : « 1 Brainstorm », « 1x Brainstorm (STA) 13 », « Brainstorm »
const DL_HEAD = /^(commander|commandants?|deck|main|mainboard|companion|compagnon|creatures?|créatures?|instants?|éphémères?|sorcery|sorceries|rituels?|artifacts?|artefacts?|enchantments?|enchantements?|planeswalkers?|lands?|terrains?|battles?|other|autres?)\s*:?\s*(\(\d+\))?$/i;
function parseDeckList(txt) {
  const idx = new Map(); for (const n of CINFO.keys()) if (!hiddenCard(n)) idx.set(normName(n), canon(n));
  const found = new Set(), unknown = [], cmds = []; let inCmd = false;
  for (let l of String(txt || '').split(/\r?\n/)) {
    l = l.trim();
    if (!l || l.startsWith('//') || l.startsWith('#')) continue;
    if (/^(sideboard|maybeboard|considering|réserve)\b/i.test(l)) break;
    if (DL_HEAD.test(l)) { inCmd = /^(commander|commandants?)\b/i.test(l); continue; }
    l = l.replace(/^(\d+)\s*x?\s+/i, '').replace(/\s+\*[A-Z]+\*\s*$/, '').replace(/\s+\([A-Za-z0-9]{2,8}\)(\s+[\w★-]+)?\s*$/, '').replace(/\s+\[[^\]]*\]\s*$/, '').trim();
    if (!l) continue;
    const k = normName(l), n = idx.get(k) || (l.includes(' // ') ? idx.get(normName(l.split(' // ')[0])) : null) || (l.includes('/') ? idx.get(normName(l.split('/')[0])) : null);
    if (n) { found.add(n); if (inCmd) cmds.push(n); } else if (!unknown.includes(l)) unknown.push(l);
  }
  return { cards: [...found], unknown, cmds };
}
function vDeck() {
  const PM = powerMap(), D = deckSources();
  if (!D.some(d => d.id === S.dSrc) && S.dSrc !== 'paste') S.dSrc = D.length ? D[0].id : 'paste';
  const opts = [['paste', 'Coller une liste'], ...D.map(d => [d.id, `${d.cmd} · ${d.who} (${plural(d.n, 'partie')}, ${d.cards.size} cartes vues)`])];
  let h = '';
  const pick = `<div class="ktools" role="group" aria-label="Deck à analyser"><label class="pill on"><span>Deck</span><select id="d-src">${opts.map(([v, t]) => `<option value="${esc(v)}"${v === S.dSrc ? ' selected' : ''}>${esc(t)}</option>`).join('')}</select></label></div>`;
  let cards = [], unknown = [], cmds = [], src = null;
  if (S.dSrc === 'paste') { const r = parseDeckList(S.dList); cards = r.cards; unknown = r.unknown; cmds = r.cmds; }
  else { src = D.find(d => d.id === S.dSrc); cards = [...src.cards]; cmds = src.cmd.split(' + '); }
  // winrate du joueur avec ce deck, et avec chaque carte dans ce deck (deck d'une liste collée : celui du même commandant)
  const dk = src || (cmds.length ? D.find(d => d.cmd === cmds.join(' + ') && d.who === 'Toi') || D.find(d => d.cmd === cmds.join(' + ')) : null) || null;
  const dg = dk ? dk.games.filter(isDec) : [], dW = dg.filter(isW).length, dWR = dg.length ? dW / dg.length : null;
  const rows = cards.map(n => { const i = CINFO.get(n) || [], e = PM.get(n); return { name: n, pw: e ? e.pw : null, cmd: cmds.includes(n) || !!(e && e.cmd), land: i[1] === 1, cmc: typeof i[0] === 'number' ? i[0] : null, cls: tyClass(i[2]) }; });
  for (const r of rows) if (cmds.includes(r.name)) r.cmd = true;
  const DP = dk ? deckPower(dk.games, PM) : new Map();
  for (const r of rows) { r.dp = DP.get(r.name) || null; r.eff = deckPw(r.pw, r.dp); }
  const nDiff = rows.filter(r => r.dp && r.dp.diff && !r.land && !r.cmd).length;
  const data = rows.filter(r => r.pw && !r.cmd), spells = data.filter(r => !r.land);
  const wsum = spells.reduce((a, r) => a + r.pw.rel, 0), avgNote = wsum ? Math.round(spells.reduce((a, r) => a + r.pw.note * r.pw.rel, 0) / wsum) : null;
  const weak = spells.filter(r => r.eff.sure < 0).sort((a, b) => a.eff.note - b.eff.note);
  const strong = spells.filter(r => r.eff.sure > 0).sort((a, b) => b.eff.note - a.eff.note);
  const title = src ? `Le deck ${esc(src.cmd)} de ${esc(src.who === 'Toi' ? 'toi' : src.who)}` : 'Ta liste';
  if (!cards.length) h += vhead('Analyser un deck', 'Choisis un deck du groupe, ou colle une liste (une carte par ligne, comme l’export de Moxfield, Archidekt ou endstep). Chaque carte reçoit sa note de puissance, calculée sur toutes les parties du groupe.');
  else h += vhead(`${title}${dWR != null ? ` : ${pc(dWR)} de victoires` : ''}${avgNote != null ? `${dWR != null ? ',' : ' :'} puissance moyenne ${avgNote}/100` : ''}`, `${plural(cards.length, 'carte')}${src ? ' vues dans ses replays (la liste complète n’est pas connue : colle-la pour tout analyser)' : ''}, dont ${plural(data.length, 'carte notée', 'cartes notées')} grâce aux parties du groupe. ${weak.length ? `${plural(weak.length, 'carte', 'cartes')} à revoir, ` : 'Aucune carte faible, '}${plural(strong.length, 'pilier', 'piliers')}.${unknown.length ? ` ${plural(unknown.length, 'nom', 'noms')} jamais vu${unknown.length > 1 ? 's' : ''} dans les parties : pas de note.` : ''}`);
  h += pick;
  if (S.dSrc === 'paste') h += `<div class="card"><label for="d-txt">Ta liste</label><textarea id="d-txt" rows="8" spellcheck="false" placeholder="1 Brainstorm&#10;1 Force of Will&#10;1 Island&#10;…">${esc(S.dList)}</textarea><p class="row"><button id="d-go">Analyser</button><span class="note">La réserve (Sideboard) est ignorée.</span></p></div>`;
  if (!cards.length) return h;
  if (!PM.size) return h + empty('Aucune partie du groupe pour noter les cartes.');
  const wrk = dWR != null ? `<div class="kpi"><span>Winrate avec le deck</span><b>${pc(dWR)}</b><small>${plural(dW, 'victoire')} sur ${plural(dg.length, 'partie')}${dk.who !== 'Toi' ? ` (${esc(dk.who)})` : ''}</small></div>` : `<div class="kpi"><span>Winrate avec le deck</span><b>–</b><small>aucune partie de ce commandant</small></div>`;
  h += `<div class="kpis">${wrk}<div class="kpi"><span>Puissance moyenne</span><b>${avgNote != null ? avgNote : '–'}<small style="display:inline">/100</small></b><small>des sorts notés, 50 = neutre</small></div><div class="kpi"><span>À revoir</span><b>${weak.length}</b><small>au-dessous de 50, hors hasard</small></div><div class="kpi"><span>Piliers</span><b>${strong.length}</b><small>au-dessus de 50, hors hasard</small></div></div>`;
  // jauge de fiabilité et ce qui a changé depuis la dernière synchro
  const gauge = deckGauge(cards, cmds, PM), snap = loadSnap(), g0 = snap && src && snap.g ? snap.g[src.id] : null;
  if (gauge != null) h += `<div class="card gauge"><div class="gp-h"><b>Fiabilité des données de ce deck : ${gauge} %</b>${g0 != null && gauge !== g0 ? `<span class="${gauge > g0 ? 'pos' : 'neg'}">${gauge > g0 ? '+' : '−'}${Math.abs(gauge - g0)} % depuis ta dernière synchro</span>` : ''}</div><div class="gp-bar"><i style="width:${gauge}%"></i>${g0 != null && g0 < gauge ? `<i class="old" style="width:${g0}%"></i>` : ''}</div><p class="note">100 % = chaque sort du deck noté sur au moins 100 parties (★★★★★). Chaque synchro du groupe fait monter la jauge : ${gauge < 30 ? 'pour l’instant les notes ne sont que des indices.' : gauge < 70 ? 'seuls les très gros écarts sont fiables.' : 'les notes deviennent des indices solides.'}</p></div>`;
  if (snap && !snap.games && S.fresh) h += `<h3 class="sec">Ta première synchro</h3><div class="card fresh"><p class="note">Tes parties sont maintenant en commun avec celles du groupe (${plural(POOL.filter(x => !x._px).length, 'partie')} au total). À chaque nouvelle synchro, cette page te montrera les notes de ton deck qui ont bougé et la jauge qui monte.</p></div>`;
  else if (snap && snap.notes) {
    const ch = cards.map(n => { const e = PM.get(n), o = snap.notes[n]; if (!e || cmds.includes(n) || (CINFO.get(n) || [])[1] === 1) return null; if (!o) return { name: n, pw: e.pw, d: null }; const d = e.pw.note - o[0]; return d && e.pw.rel > o[1] ? { name: n, pw: e.pw, d } : null; }).filter(Boolean).sort((a, b) => (b.d == null) - (a.d == null) || Math.abs(b.d) - Math.abs(a.d)).slice(0, 8);
    const ng = POOL.filter(x => !x._px).length - (snap.games || 0);
    if (ch.length || S.fresh) h += `<h3 class="sec">Depuis ta dernière synchro</h3><div class="card${S.fresh ? ' fresh' : ''}"><p class="note">${ng > 0 ? `${plural(ng, 'nouvelle partie', 'nouvelles parties')} dans le groupe depuis le ${esc(new Date(snap.at).toLocaleDateString('fr-FR', { day: 'numeric', month: 'long' }))}. ` : ''}${ch.length ? 'Les notes de ce deck qui ont le plus bougé (une session les déplace souvent de quelques points par hasard) :' : 'Aucune note de ce deck n’a bougé.'}</p>${ch.length ? `<div class="sugs">${ch.map(c => `<button type="button" class="sug" data-cardpop="${esc(c.name)}">${thumb(c.name, 'sm')}<span>${esc(c.name)}</span><b>${c.pw.note}</b>${c.d == null ? '<span class="dl nw">nouvelle</span>' : `<span class="dl ${c.d > 0 ? 'up' : 'dn'}">${c.d > 0 ? '+' : '−'}${Math.abs(c.d)}</span>`}</button>`).join('')}</div>` : ''}</div>`;
  }
  const wk = new Set(weak.map(r => r.name)), st = new Set(strong.map(r => r.name));
  const all = [...rows].sort((a, b) => (b.pw ? b.pw.note : -1) - (a.pw ? a.pw.note : -1) || a.name.localeCompare(b.name));
  h += `<h3 class="sec">Les cartes du deck</h3><div class="card">${dk ? `<p class="note">${nDiff ? `${plural(nDiff, 'carte se comporte', 'cartes se comportent')} nettement autrement dans ce deck que dans le reste du groupe (marquées « Différente ici »).` : 'Aucune carte ne se comporte, de façon sûre, autrement dans ce deck que dans le reste du groupe : les écarts entre « Puissance » et « Dans ce deck » peuvent tous venir du hasard pour l’instant.'}</p>` : ''}<div class="scroll"><table class="stack pwt" id="d-table"><thead><tr><th>Carte</th><th class="n">Puissance</th><th>Fiabilité</th><th class="n" title="La même note, calculée seulement sur les parties de ce deck">Dans ce deck</th></tr></thead><tbody>${all.map(r => `<tr data-cardpop="${esc(r.name)}" tabindex="0" class="dkr"><td class="nm"><div class="nmw">${thumb(r.name)}<div><span class="cn">${tailPips(r.name, costPips(r.name))}</span>${r.cmd ? '<span class="tag">commandant</span>' : ''}${wk.has(r.name) ? '<span class="vd v1">À revoir</span>' : st.has(r.name) ? '<span class="vd v3">Pilier</span>' : ''}<small class="ty">${esc(tyClassFr(r.cls)) || 'Type inconnu'}${r.cmc != null && !r.land ? ` · coût ${r.cmc}` : ''}</small></div></div></td><td class="n">${r.pw ? pwB(r.pw) : '<small>pas de données</small>'}</td><td>${r.pw ? `${stars(r.pw.stars, r.pw.rel)}<small class="rel">${plural(r.pw.rel, 'partie')} · entre ${r.pw.lo} et ${r.pw.hi}</small>` : ''}</td><td class="n">${dk ? dpCell(r.dp) : '<small>–</small>'}</td></tr>`).join('')}${unknown.map(n => `<tr><td class="nm"><span class="cn">${esc(n)}</span></td><td class="n"><small>jamais vue</small></td><td></td><td></td></tr>`).join('')}</tbody></table></div></div>`;
  h += `<details class="card"><summary>Comment ça marche</summary><ul class="help"><li>Chaque carte reçoit sa <b>note de puissance</b> (onglet Cartes) : victoires en plus ou en moins que prévu quand elle est jouée ou vue en main, sur toutes les parties du groupe, quel que soit le deck. 50 = neutre.</li><li><b>À revoir</b> et <b>Piliers</b> : seulement quand toute la fourchette de la note est au-dessous (ou au-dessus) de 50, donc quand l’écart ne peut plus venir du hasard. Une carte change le résultat de quelques points au plus : il faut souvent plus de 100 parties pour en être sûr.</li><li><b>Dans ce deck</b> : la même note, calculée seulement sur les parties de ce deck. Une carte peut être bonne en général et moins bonne ici (ou l’inverse), mais avec peu de parties l’écart vient le plus souvent du hasard. <b>Différente ici</b> = l’écart avec le reste du groupe est trop grand pour être du hasard (en tenant compte du nombre de cartes comparées) ; Pilier et À revoir suivent alors la note de ce deck, sinon celle du groupe.</li><li>Une note dépend des parties où la carte est passée : plus vous synchronisez, plus elle est fiable. Les terrains et le commandant ne comptent ni dans la moyenne ni dans les cartes à revoir : leur note est dans le tableau.</li></ul></details>`;
  return h;
}

/* ---------- decks adverses ---------- */
function curveTypes(names, opp, noCurve) {
  let h = '';
  const nl = noCurve ? [] : names.filter(n => CINFO.get(n)[1] !== 1 && typeof CINFO.get(n)[0] === 'number');
  if (nl.length) {
    const b = [0, 1, 2, 3, 4, 5, 6].map(k => nl.filter(n => Math.min(6, Math.round(CINFO.get(n)[0])) === k).sort()), mx = Math.max(1, ...b.map(x => x.length));
    h += `<div class="card"><h3>Coût moyen ${opp ? 'de ses' : 'de tes'} sorts\u00a0: ${f1(avg(nl.map(n => CINFO.get(n)[0])))}</h3><p class="note">Courbe de mana des ${plural(nl.length, 'carte')} hors terrains ${opp ? 'vues dans ce deck' : 'que tu as vues'}. Survole une barre pour voir les cartes.</p>
      <div class="curve${opp ? ' o' : ''}">${b.map((l, k) => `<div class="cv" title="${esc(l.length ? `Coût ${k === 6 ? '6 ou plus' : k} : ${l.join(', ')}` : `Aucune carte de coût ${k}`)}"><span>${l.length || ''}</span><i style="height:${(78 * l.length / mx).toFixed(1)}%"></i><small>${k === 6 ? '6+' : k}</small></div>`).join('')}</div></div>`;
  }
  if (names.length) {
    const ty = TY.map(([en, , pl]) => [pl, names.filter(n => new RegExp('\\b' + en + '\\b').test(String(CINFO.get(n)[2] || '')))]).filter(([, l]) => l.length), mx = Math.max(1, ...ty.map(([, l]) => l.length));
    const cc = ['W', 'U', 'B', 'R', 'G', 'M', 'C'].map(k => [k, names.filter(n => ccls(n) === k).length]).filter(([, v]) => v);
    h += `<div class="card"><h3>${opp ? 'Ce qu’il joue' : 'Ce que tu joues'}</h3><p class="note">Cartes différentes ${opp ? 'vues dans ce deck' : 'vues avec ce deck'}, par type.</p>${ty.map(([pl, l]) => `<div class="hbar${opp ? '' : ' a'}" title="${esc(l.slice().sort().join(', '))}"><span>${pl}</span><div><i style="width:${(100 * l.length / mx).toFixed(1)}%"></i></div><b>${l.length}</b></div>`).join('')}
      ${cc.length ? `<div class="ccount">${cc.map(([k, v]) => `<span>${k === 'M' ? 'Multicolores' : k === 'C' ? 'Incolores' : idPips(k)} ${v}</span>`).join('')}</div>` : ''}</div>`;
  }
  return h;
}
// cartes d'un deck adverse, à partir des parties jouées contre lui
function oppDeckCards(l) {
  const m = new Map();
  for (const g of l) for (const [n, c] of Object.entries(g.oppCards || {})) {
    let o = m.get(n); if (!o) { o = { name: n, g: 0, pl: 0, t: [], w: 0, nd: 0, x: 0 }; m.set(n, o); }
    o.g++;
    if (played(c)) { o.pl++; const tr = rnd(c.p); if (tr != null) o.t.push(tr); if (isDec(g)) { o.nd++; if (g.res === 'L') o.w++; } o.x += c.x || 0; }
  }
  return [...m.values()];
}
function oppFiche(cmd, l, deck, R) {
  const N = l.length, parts = cmd.split(' + '), cs = new Set(parts), lm = l.filter(g => g.mine);
  const list = oppDeckCards(l).filter(r => !cs.has(r.name));
  const dc = l.filter(isDec), dW = dc.filter(g => g.res === 'L').length;
  const theirWr = x => x.length ? x.filter(g => g.res === 'L').length / x.length : null;
  // son commandant
  const id = identity([cmd]), cols = id && id !== 'C' ? id.split('').map(c => `var(--m${c})`) : ['var(--mC)'];
  const frame = cols.length > 1 ? `linear-gradient(135deg,${cols.join(',')})` : cols[0];
  const cast = l.filter(g => (g.oppCmdCasts || []).length), t1 = avg(cast.map(g => rnd(g.oppCmdCasts[0])));
  const cw = dc.filter(g => (g.oppCmdCasts || []).length), cl = dc.filter(g => !(g.oppCmdCasts || []).length);
  const pilots = bucket(l.filter(g => g.opp), g => g.opp).map(([k, x]) => `${esc(k)}${x.length > 1 ? ` (${x.length})` : ''}`).join(', ');
  let h = `<div class="profile"><div class="cmdcard" style="--frameg:${frame}"><div class="cc-in">
      <div class="cc-head">${ccArt(parts)}<div class="cc-names">${parts.map(p => `<div class="cc-top"><b>${esc(p)}</b>${costPips(p)}</div>`).join('')}
      <div class="cc-type">${esc(typeFr((CINFO.get(parts[0]) || [])[2]) || 'Commandant')}, son commandant</div></div></div>
      <div class="cc-box">
        ${rankTxt(R, cmd) ? `<p>${rankTxt(R, cmd)}</p>` : ''}
        <p>Lancé dans <b>${plural(cast.length, 'partie')}</b> sur ${N}.</p>
        ${t1 != null ? `<p>Premier lancement : <b>tour ${f1(t1)}</b> en moyenne.</p>` : ''}
        ${cw.length && cl.length ? `<p>Quand il arrive en jeu, ce deck gagne <b>${pc(theirWr(cw))}</b> des parties, contre ${pc(theirWr(cl))} sinon.${sig(pval(cw.filter(g => g.res === 'L').length, cw.length, cl.filter(g => g.res === 'L').length, cl.length))}</p>` : cw.length ? `<p>Quand il arrive en jeu, ce deck gagne <b>${pc(theirWr(cw))}</b> des parties.</p>` : ''}
        ${pilots ? `<p>Joué par ${pilots}.</p>` : ''}
      </div></div></div>${curveTypes(list.map(r => r.name).filter(n => CINFO.has(n)), 1)}</div>`;
  // sa liste reconstituée, par type
  const groups = new Map();
  for (const r of list) { const t = typeOf(r.name); const k = t ? t[2] : 'Type inconnu'; if (!groups.has(k)) groups.set(k, []); groups.get(k).push(r); }
  const order = [...TY.map(t => t[2]), 'Type inconnu'];
  const cmc = n => (CINFO.get(n) || [])[0] ?? 99;
  const li = r => `<li class="${r.pl ? '' : 'seen'}" title="${esc(r.pl ? `Jouée dans ${plural(r.pl, 'partie')}${r.t.length ? `, au tour ${f1(avg(r.t))} en moyenne` : ''}${r.x ? `, ${r.x} dégâts` : ''}` : 'Vue sans être jouée (cimetière, exil ou révélée)')}"${chipAttr(r.name)}><span class="dl-n">${thumb(r.name, 'sm')}<span>${tailPips(r.name, costPips(r.name))}</span></span><span class="dl-f"><i style="width:${(30 * r.g / N).toFixed(1)}px"></i>${r.g}/${N}</span></li>`;
  const dl = order.filter(k => groups.has(k)).map(k => { const g = groups.get(k).sort((a, b) => b.g - a.g || cmc(a.name) - cmc(b.name) || a.name.localeCompare(b.name)); return `<div class="dl-g"><h4>${esc(k)} <small>${g.length}</small></h4><ul>${g.map(li).join('')}</ul></div>`; }).join('');
  h += list.length ? `<div class="card"><h3>Sa liste, reconstituée\u00a0: ${plural(list.length, 'carte vue', 'cartes vues')}</h3><p class="note">Tout ce qu'il a joué ou montré en ${plural(N, 'partie')}${lm.length === N ? ' contre toi' : lm.length ? `, dont ${lm.length} contre toi` : ''}. ${N > 1 ? `${N}/${N} : vue dans chaque partie. ` : ''}En italique : vue sans être jouée (défaussée, exilée, révélée…). Survole une carte pour son tour moyen.</p><div class="dlist">${dl}</div></div>` : '';
  // ses cartes clés, son début de partie, vos parties
  const isLand = n => (CINFO.get(n) || [])[1] === 1;
  const key = list.filter(r => !isLand(r.name) && r.nd >= 2 && dc.length - r.nd >= 1).map(r => ({ r, d: r.w / r.nd - (dW - r.w) / (dc.length - r.nd) })).filter(x => x.d > 0).sort((a, b) => b.d - a.d).slice(0, 6);
  const early = list.filter(r => !isLand(r.name)).map(r => ({ r, e: r.t.filter(t => t <= 2).length })).filter(x => x.e).sort((a, b) => b.e - a.e || a.r.name.localeCompare(b.r.name)).slice(0, 8);
  const dmg = list.filter(r => r.x).sort((a, b) => b.x - a.x).slice(0, 5);
  const rec = x => { const s = wl(x); return s.n ? `${s.w}–${s.l}${s.d ? '–' + s.d : ''} <small>${pc(s.w / s.n)}</small>` : '–'; };
  const firstT = (x, k) => { const v = x.map(g => (g[k] || [])[0]).filter(t => t != null).map(rnd); return v.length ? 'tour ' + f1(avg(v)) + (v.length < x.length ? ` <small>${v.length}/${x.length} parties</small>` : '') : 'jamais lancé'; };
  const wonT = avg(l.filter(g => g.res === 'L').map(g => rnd(g.turns)).filter(Boolean));
  const eb = bucket(l.filter(g => g.end), g => g.end).map(([k, x]) => `${esc(END[k] || k)} (${x.length})`).join(', ');
  let mine = '';
  const Gd = lm.filter(g => g.deck === deck);
  if (Gd.length >= 3) {
    const rows = cardRows(Gd, R).filter(r => !r.land && !r.cmd && r.seen >= 2 && r.notSeen >= 1 && r.delta != null);
    const best = rows.filter(r => r.delta > 0).sort((a, b) => b.delta - a.delta).slice(0, 4), worst = rows.filter(r => r.delta < 0).sort((a, b) => a.delta - b.delta).slice(0, 4);
    const chip = r => `<span class="${r.delta > 0 ? 'p' : 'o'}"${chipAttr(r.name)}>${esc(r.name)} <small>${pts(r.delta)}</small></span>`;
    if (best.length || worst.length) mine = `<p>Avec ${esc(shortDeck(deck))}, tes cartes qui pèsent le plus contre lui (vues au moins 2 fois) :</p><div class="chips">${best.map(chip).join('')}${worst.map(chip).join('')}</div>`;
  }
  h += `<div class="two"><div class="card"><h3>Ses cartes clés</h3>
      ${key.length ? `<p class="note">Quand il joue ces cartes, ce deck gagne plus souvent que d'habitude :</p><div class="chips">${key.map(x => `<span class="o"${chipAttr(x.r.name)}>${esc(x.r.name)} <small>${pts(x.d)}</small></span>`).join('')}</div>` : `<p class="note">Il faut au moins 2 parties où il joue une carte, et une sans, pour la juger.</p>`}
      ${early.length ? `<p class="note" style="margin-top:14px">Ses premiers tours (sorts joués à ses tours 1 et 2) :</p><div class="chips">${early.map(x => `<span${chipAttr(x.r.name)}>${esc(x.r.name)} <small>×${x.e}</small></span>`).join('')}</div>` : ''}
      ${dmg.length ? `<p class="note" style="margin-top:14px">Ses cartes qui ${lm.length === N ? 't’infligent' : 'infligent'} le plus de dégâts :</p><div class="chips">${dmg.map(r => `<span class="o"${chipAttr(r.name)}>${esc(r.name)} <small>${r.x}</small></span>`).join('')}</div>` : ''}</div>
    <div class="card"><h3>Ses parties</h3><div class="kv"><div><span>Durée moyenne</span><b>${(() => { const v = l.map(g => rnd(g.turns)).filter(Boolean); return v.length ? f1(avg(v)) + ' tours' : '–'; })()}</b></div><div><span>Il gagne en moyenne au</span><b>${wonT == null ? '–' : 'tour ' + f1(wonT)}</b></div><div><span>Son commandant arrive</span><b>${firstT(l, 'oppCmdCasts')}</b></div><div><span>Ses mulligans</span><b>${f1(avg(l.map(g => g.oppMull || 0)))} par partie</b></div></div>
      ${eb ? `<p class="note">Fins de partie : ${eb}.</p>` : ''}
      ${lm.length ? `<h4 class="sub">Contre toi : ${plural(lm.length, 'partie')}</h4><div class="kv"><div><span>Ton bilan on the play</span><b>${rec(lm.filter(g => g.play === 'play'))}</b></div><div><span>Ton bilan on the draw</span><b>${rec(lm.filter(g => g.play === 'draw'))}</b></div><div><span>Ton commandant arrive</span><b>${firstT(lm, 'cmdCasts')}</b></div></div>${mine}` : `<p class="note">Tu ne l’as pas encore affronté.</p>`}</div></div>`;
  return h;
}
function vAdv() {
  const P = RF(), Gf = GF(), Mf = MF();
  if (!P.length && !Mf.length) return noData();
  const grp = P.some(g => !g.mine);
  // chaque deck joué par un autre joueur que toi, vu de son côté : tes adversaires, et les deux joueurs des parties de tes amis
  const app = [];
  for (const g of P) { if (g.oppCmd) app.push(g); if (!g.mine && g.myCmd) app.push(flip(g)); }
  const groups = bucket(app, g => g.oppCmd), unk = P.filter(g => !g.oppCmd).length;
  const deck = S.f.deck || topDeck(Gf), R = cmdRatings(P), order = R.order;
  // titre : le meilleur commandant vu dans au moins 3 parties (sinon le premier du classement)
  const best = R.ranked ? order[0] : null;
  let h;
  if (best || order.length) {
    let whoB = '';
    if (best) { const faced = P.filter(g => g.mine && g.oppCmd === best.name).length; whoB = best.me ? `C’est ton deck${best.opp ? `, joué aussi ${plural(best.opp, 'fois', 'fois')} par ${grp ? 'd’autres joueurs' : 'tes adversaires'}` : ''}.` : faced ? `Tu l'as affronté ${plural(faced, 'fois', 'fois')}.` : 'Tu ne l’as pas encore affronté.'; }
    h = best ? vhead(`Le meilleur commandant : ${tailPips(best.name, cmdPips(best.name, 1))}`, `Force estimée <b>${pc(best.force)}</b> : ses chances de battre un commandant moyen de ces parties. Il a gagné ${best.w} de ses ${plural(best.nd, 'partie')}. ${whoB} ${plural(R.ranked, 'commandant classé', 'commandants classés')} d'après ${grpTxt(P, P.length)}, les tiens et ceux ${grp ? 'des autres joueurs' : 'de tes adversaires'}.`, heroPic(best.name))
      : vhead(grp ? 'Les commandants du groupe' : 'Les commandants de tes parties', 'Il faut au moins 3 parties avec un commandant pour le classer.');
    const few = order.filter(o => !o.rank).length;
    h += `<h3 class="sec">Le classement des commandants</h3><div class="card"><p class="note">Clique sur un commandant pour ouvrir la fiche de son deck. La force tient compte des adversaires rencontrés : battre un commandant fort compte plus que battre un commandant faible. Elle reste proche de 50 % tant qu'un commandant a peu de parties. Elle mélange le deck et son pilote.${few ? ' En gris : moins de 3 parties, pas encore classé.' : ''}${S.f.deck ? ' Le classement compte toutes les parties, quel que soit le deck choisi en haut.' : ''}</p>
      <div class="scroll"><table class="stack" id="r-table"><thead><tr><th>Commandant</th><th class="n">Force</th><th class="barc">${forceHead()}</th><th class="n">Parties</th><th class="n">V–D</th><th class="n">Winrate</th><th>Joué par</th></tr></thead><tbody>${order.map(o => {
        const pil = [...o.pilots].sort((a, b) => b[1] - a[1]).slice(0, 3).map(([k, v]) => `${esc(k)}${v > 1 ? ` (${v})` : ''}`);
        return `<tr class="cmd-r${o.rank ? '' : ' few'}" data-cmd="${esc(o.name)}" tabindex="0"><td class="nm"><div class="nmw"><span class="rkn" aria-label="Rang">${o.rank || '–'}</span>${cmdThumb(o.name)}<span class="cn">${tailPips(o.name, cmdPips(o.name))}</span></div></td><td class="n"><b>${pc(o.force)}</b></td><td class="barc" data-l="Force et marge d'incertitude">${forceBar(o)}</td><td class="n">${o.n}</td><td class="n">${o.w}–${o.nd - o.w}</td><td class="n">${pc(o.nd ? o.w / o.nd : null)}</td><td>${o.me ? whoTag('me') : ''}${pil.join(', ')}${o.pilots.size > 3 ? '…' : ''}</td></tr>`;
      }).join('')}</tbody></table></div></div>`;
  } else h = vhead(grp ? 'Les commandants du groupe' : 'Les commandants de tes parties', 'Les commandants s’afficheront dès que des replays auront été lus.');
  if (groups.length) {
    const [c0, l0] = groups[0];
    h += `<h3 class="sec">Fiche de chaque deck${grp ? '' : ' adverse'}</h3><div class="card od-list"><p class="note">Le deck ${grp ? 'le plus vu' : 'que tu croises le plus'} : <b>${esc(c0)}</b> (${plural(l0.length, 'partie')} sur ${P.length}). Clique sur un deck pour ouvrir sa fiche : sa force, sa liste reconstituée${grp ? ' avec les parties de tout le groupe' : ''}, sa courbe de mana, ses cartes clés et tes parties contre lui. Point et bande : ton winrate contre lui.${unk ? ` ${plural(unk, 'partie')} sans commandant adverse identifié n'${unk > 1 ? 'y sont' : 'y est'} pas.` : ''}</p>`;
    for (const [cmd, l] of groups) {
      const lm = l.filter(g => g.mine), s = wl(lm), nc = new Set(l.flatMap(g => Object.keys(g.oppCards || {}))).size - (cmd.split(' + ').filter(p => l.some(g => (g.oppCards || {})[p])).length);
      const open = S.openDecks.has(cmd);
      h += `<details class="mu od" data-od="${esc(cmd)}"${open ? ' open' : ''}><summary><span class="mu-n">${cmdThumb(cmd)}<span>${tailPips(cmd, cmdPips(cmd))}</span></span><span class="mu-r">${plural(l.length, 'partie')}, ${plural(nc, 'carte vue', 'cartes vues')}, ${lm.length ? `tu gagnes <b>${pc(s.n ? s.w / s.n : null)}</b>` : 'jamais affronté'}</span><span class="mu-b">${lm.length ? wrBar(s.w, s.n) : ''}</span></summary>${open ? oppFiche(cmd, l, deck, R) : '<div class="od-body"></div>'}</details>`;
    }
    h += `<p style="margin-top:12px"><button class="ghost" data-goside="opp">Voir toutes les cartes ${grp ? 'des autres joueurs' : 'de tes adversaires'}, une par une</button></p></div>`;
  }
  const oid = g => g.oppCmd ? identity([g.oppCmd]) : '';
  const kn = Gf.filter(g => oid(g));
  const dm = new Map(); for (const g of Gf) for (const [n, v] of Object.entries(g.dmg || {})) dm.set(n, (dm.get(n) || 0) + v);
  const dmTop = [...dm].sort((a, b) => b[1] - a[1]).slice(0, 10);
  if (Gf.length || Mf.length) {
    h += `<h3 class="sec">Tes adversaires en général</h3><div class="two">`;
    h += facet('Par adversaire', bucket(Mf.length ? Mf : Gf, x => x._opp || x.opp || 'Inconnu'), 'Ton winrate contre chaque joueur.', Mf.length ? 'Matchs' : 'Parties');
    if (kn.length) h += facet('Par combinaison de couleurs', bucket(kn, oid).map(([cid, l]) => [cid, l, `<span class="cn">${esc(comboName(cid))}</span>${idPips(cid)}`]), 'Couleurs du commandant adverse.') + facet('Contre chaque couleur', ['W', 'U', 'B', 'R', 'G'].map(c => [FR_COL[c], kn.filter(g => oid(g).includes(c)), `<span class="cn">${FR_COL[c]}</span>${idPips(c)}`]), 'Une partie compte pour chaque couleur du commandant adverse.');
    if (dmTop.length) h += `<div class="card"><h3>Ce qui t'inflige le plus de dégâts</h3><p class="note">Total des dégâts relevés dans le journal de partie, sur ${plural(Gf.length, 'partie')}.</p>${dmTop.map(([n, v]) => `<div class="hbar cp"${chipAttr(n)}><span>${esc(n)}</span><div><i style="width:${(100 * v / dmTop[0][1]).toFixed(1)}%"></i></div><b>${v}</b></div>`).join('')}</div>`;
    h += '</div>';
  }
  return h;
}

/* ---------- analyse ---------- */
function vAnalyse() {
  const Gf = GF();
  if (!Gf.length) return noData();
  const tb = (v, cuts, labels) => { if (v == null) return null; for (let i = 0; i < cuts.length; i++) if (v <= cuts[i]) return labels[i]; return labels[labels.length - 1]; };
  const days = ['dimanche', 'lundi', 'mardi', 'mercredi', 'jeudi', 'vendredi', 'samedi'];
  const D = (sec, title, rows, note) => ({ sec, title, rows, note });
  const defs = [
    D(0, 'Qui commence', bucket(Gf, g => g.play === 'play' ? 'On the play' : g.play === 'draw' ? 'On the draw' : null, ['On the play', 'On the draw'])),
    D(0, 'Tes mulligans', bucket(Gf, g => g.mull >= 2 ? '2 ou plus' : g.mull === 1 ? '1 mulligan' : 'Aucun', ['Aucun', '1 mulligan', '2 ou plus'])),
    D(0, 'Mulligans de l’adversaire', bucket(Gf, g => g.oppMull >= 2 ? '2 ou plus' : g.oppMull === 1 ? '1 mulligan' : 'Aucun', ['Aucun', '1 mulligan', '2 ou plus'])),
    D(0, 'Terrains en main de départ', bucket(Gf, g => g.openLands == null ? null : tb(g.openLands, [1, 2, 3, 4], ['0 ou 1', '2', '3', '4', '5 ou plus']), ['0 ou 1', '2', '3', '4', '5 ou plus'])),
    D(0, 'Coût moyen des sorts en main de départ', bucket(Gf, g => g.openCmc == null ? null : tb(g.openCmc, [1.5, 2.5, 3.5], ['1,5 ou moins', '1,6 à 2,5', '2,6 à 3,5', 'plus de 3,5']), ['1,5 ou moins', '1,6 à 2,5', '2,6 à 3,5', 'plus de 3,5'])),
    D(1, 'Terrains posés à tes 4 premiers tours', bucket(Gf.filter(g => rnd(g.turns) >= 4 && g.play), g => { const n = new Set((g.land || []).map(rnd).filter(t => t <= 4)).size; return n >= 4 ? '4 sur 4' : n === 3 ? '3 sur 4' : '2 ou moins'; }, ['4 sur 4', '3 sur 4', '2 ou moins']), 'Parties d’au moins 4 tours.'),
    D(1, 'Sorts lancés à tes 3 premiers tours', bucket(Gf.filter(g => g.cast), g => { const n = (g.cast || []).filter(t => rnd(t) <= 3).length; return n >= 3 ? '3 ou plus' : String(n); }, ['0', '1', '2', '3 ou plus'])),
    D(2, 'Ton commandant : premier lancement', bucket(Gf, g => { const c = g.cmdCasts || []; if (!c.length) return 'Jamais lancé'; const t = rnd(c[0]); return t <= 3 ? 'Tours 1 à 3' : t <= 5 ? 'Tours 4 et 5' : 'Tour 6 ou après'; }, ['Tours 1 à 3', 'Tours 4 et 5', 'Tour 6 ou après', 'Jamais lancé'])),
    D(2, 'Nombre de lancements de ton commandant', bucket(Gf, g => { const n = (g.cmdCasts || []).length; return n >= 3 ? '3 ou plus' : String(n); }, ['0', '1', '2', '3 ou plus'])),
    D(2, 'Commandant adverse lancé', bucket(Gf, g => { const c = g.oppCmdCasts || []; if (!c.length) return 'Jamais'; const t = rnd(c[0]); return t <= 3 ? 'Avant son tour 4' : 'Tour 4 ou après'; }, ['Avant son tour 4', 'Tour 4 ou après', 'Jamais'])),
    D(3, 'Durée de la partie', bucket(Gf, g => g.turns ? tb(rnd(g.turns), [4, 6, 8, 10], ['4 tours ou moins', '5 ou 6 tours', '7 ou 8 tours', '9 ou 10 tours', '11 tours ou plus']) : null, ['4 tours ou moins', '5 ou 6 tours', '7 ou 8 tours', '9 ou 10 tours', '11 tours ou plus'])),
    D(3, 'Manche du match', bucket(Gf, g => g.g ? 'Manche ' + g.g : null, ['Manche 1', 'Manche 2', 'Manche 3'])),
    D(3, 'Mode', bucket(Gf, g => g.stakes === 'ranked' ? 'Classé' : g.stakes === 'casual' ? 'Non classé' : null, ['Classé', 'Non classé'])),
    D(3, 'Moment de la journée', bucket(Gf, g => { const hr = new Date(g._t).getHours(); return hr < 6 ? 'Nuit (0 h – 6 h)' : hr < 12 ? 'Matin' : hr < 18 ? 'Après-midi' : 'Soir'; }, ['Matin', 'Après-midi', 'Soir', 'Nuit (0 h – 6 h)'])),
    D(3, 'Jour de la semaine', bucket(Gf, g => days[new Date(g._t).getDay()], ['lundi', 'mardi', 'mercredi', 'jeudi', 'vendredi', 'samedi', 'dimanche']))
  ];
  // le facteur qui fait le plus varier le winrate (groupes d'au moins 5 parties)
  let top = null, nTest = 0;
  // facteurs qui dépendent du déroulé de la partie : des conséquences, pas des causes ; ils restent dans les tableaux, pas en titre
  const AFTER = /premiers tours|commandant|Durée/i;
  for (const df of defs) {
    const r = df.rows.map(([k, l]) => [k, wl(l)]).filter(([, s]) => s.n >= 5); if (r.length < 2) continue;
    r.sort((a, b) => a[1].w / a[1].n - b[1].w / b[1].n);
    const lo = r[0], hi = r[r.length - 1], p = pval(hi[1].w, hi[1].n, lo[1].w, lo[1].n);
    if (AFTER.test(df.title)) continue;
    nTest += r.length - 1;
    if (p != null && (!top || p < top.p)) top = { df, lo, hi, p };
  }
  // en testant beaucoup de facteurs, l'un d'eux sort toujours par hasard : le seuil est divisé par le nombre de comparaisons
  if (top && !(top.p != null && top.p < 0.05 / Math.max(1, nTest))) top = null;
  const wrS = x => pc(x[1].w / x[1].n);
  let h = top ? vhead(`Ce qui pèse le plus : ${esc(top.df.title.charAt(0).toLowerCase() + top.df.title.slice(1))}`, `<b>${wrS(top.hi)}</b> de victoires pour «\u00a0${esc(top.hi[0])}\u00a0» (${plural(top.hi[1].n, 'partie')}), contre <b>${wrS(top.lo)}</b> pour «\u00a0${esc(top.lo[0])}\u00a0» (${plural(top.lo[1].n, 'partie')}). La différence reste nette même en tenant compte de tous les facteurs testés.`)
    : vhead('Ce qui fait varier ton winrate', `Aucun facteur ne se détache encore de façon sûre sur ${plural(Gf.length, 'partie')}. Les écarts des tableaux ci-dessous peuvent venir du hasard : fie-toi aux bandes, pas aux points.`);
  h += '<p class="note">Dans chaque tableau, le point est ton winrate et la bande montre où se situe probablement ta vraie valeur (intervalle de confiance à 95 %). Moins il y a de parties, plus elle est large.</p>';
  const SECS = ['Le début de partie', 'Tes premiers tours', 'Les commandants', 'Le contexte'];
  SECS.forEach((t, i) => { const cards = defs.filter(df => df.sec === i).map(df => facet(df.title, df.rows, df.note)).join(''); if (cards) h += `<h3 class="sec">${t}</h3><div class="cols">${cards}</div>`; });
  const eb = bucket(Gf.filter(g => g.end), g => g.end);
  const Wn = Gf.filter(isW), Ln = Gf.filter(g => g.res === 'L');
  const dW = Wn.map(g => g.dur).filter(Boolean), dL = Ln.map(g => g.dur).filter(Boolean);
  const curve = (list, key) => { const pts = []; for (let r = 1; r <= 12; r++) { const v = list.map(g => (g[key] || [])[2 * r - 2]).filter(x => typeof x === 'number'); if (v.length >= 2) pts.push([r, avg(v)]); } return pts; };
  const cw = curve(Wn, 'lifeMe'), cl = curve(Ln, 'lifeMe'), ow = curve(Wn, 'lifeOpp'), ol = curve(Ln, 'lifeOpp');
  const hasLife = cw.length + cl.length >= 3;
  if (eb.length || dW.length || dL.length || hasLife) h += '<h3 class="sec">La fin de partie</h3>';
  if (eb.length || dW.length || dL.length) {
    h += '<div class="two">';
    if (eb.length) h += `<div class="card"><h3>Comment finissent tes parties</h3><div class="scroll"><table><thead><tr><th>Fin</th><th class="n">Tes victoires</th><th class="n">Tes défaites</th></tr></thead><tbody>${eb.map(([k, l]) => `<tr><td>${esc(END[k] || k)}</td><td class="n">${l.filter(isW).length}</td><td class="n">${l.filter(g => g.res === 'L').length}</td></tr>`).join('')}</tbody></table></div><p class="note">En victoire, c'est l'adversaire qui abandonne ou tombe à 0 ; en défaite, c'est toi.</p></div>`;
    if (dW.length || dL.length) h += `<div class="card"><h3>Temps de jeu</h3><div class="kpis" style="margin:0"><div class="kpi"><span>Une victoire</span><b>${dW.length ? Math.round(avg(dW) / 60) + '<span class="u"> min</span>' : '–'}</b></div><div class="kpi"><span>Une défaite</span><b>${dL.length ? Math.round(avg(dL) / 60) + '<span class="u"> min</span>' : '–'}</b></div></div><p class="note">${(Math.round((dW.reduce((a, b) => a + b, 0) + dL.reduce((a, b) => a + b, 0)) / 360) / 10).toLocaleString('fr-FR')} h de jeu analysées au total.</p></div>`;
    h += '</div>';
  }
  if (hasLife) {
    h += `<div class="card"><h3>Points de vie au début de chaque tour</h3>${fig('ch-life', [['var(--win)', 'Toi, parties gagnées'], ['var(--loss)', 'Toi, parties perdues'], ['var(--win)', 'Adversaire, parties gagnées', 1], ['var(--loss)', 'Adversaire, parties perdues', 1]], 300)}${twin(['Tour', 'Toi (gagnées)', 'Toi (perdues)', 'Adversaire (gagnées)', 'Adversaire (perdues)'], [...new Set([...cw, ...cl, ...ow, ...ol].map(p => p[0]))].sort((a, b) => a - b).map(r => [r, ...[cw, cl, ow, ol].map(c => { const p = c.find(q => q[0] === r); return p ? f1(p[1]) : '–'; })]))}</div>`;
    setTimeout(() => chart('ch-life', [{ name: 'Toi, gagnées', color: 'var(--win)', pts: cw }, { name: 'Toi, perdues', color: 'var(--loss)', pts: cl }, { name: 'Adversaire, gagnées', color: 'var(--win)', pts: ow, dash: 1 }, { name: 'Adversaire, perdues', color: 'var(--loss)', pts: ol, dash: 1 }], { xFmt: v => 'tour ' + Math.round(v), xTip: v => 'Début du tour ' + v, yFmt: v => f1(v) }));
  }
  return h;
}

/* ---------- historique ---------- */
function vHist() {
  // chaque joueur du groupe : toi (tu peux masquer ou compter tes matchs) et tes amis (lecture seule)
  const srcs = [{ key: '', name: 'Toi', mine: true, M, G, hidden, KEEP, rp: S.rp }];
  for (const [k, o] of S.others) if (o.set) srcs.push({ key: k || '/', name: o.set.me || (S.reg.get(k) || {}).name || 'Ami', mine: false, M: o.set.M, G: o.set.G, hidden: o.set.hidden, KEEP: o.set.KEEP, rp: o.rp || new Map() });
  if (S.histP !== '*' && !srcs.some(x => x.key === S.histP)) S.histP = '';
  const selP = srcs.find(x => x.key === S.histP), sameP = x => !x.mine && selP && !selP.mine && normName(x.name) === normName(selP.name);
  const use = S.histP === '*' ? srcs : srcs.filter(x => x.key === S.histP || sameP(x)), all = S.histP === '*';
  const items = [], seenM = new Set(); // un même match peut être chez deux espaces d'un joueur (ancien et nouveau compte), ou chez deux joueurs
  for (const src of use) {
    const lo = src.mine ? S.showHidden : false;
    for (const m of src.M) if (inF(m, 1, lo, src.hidden, !src.mine) && !seenM.has(normName(src.name) + '|' + m.id) && seenM.add(normName(src.name) + '|' + m.id)) items.push({ t: m._t, m, games: m._games, hk: 'm:' + m.id, src });
    const orphans = new Map(); for (const g of src.G) if (!g.m && inF(g, 0, lo, src.hidden, !src.mine)) { if (!orphans.has(g.rid)) orphans.set(g.rid, []); orphans.get(g.rid).push(g); }
    for (const [rid, gs] of orphans) items.push({ t: gs[0]._t, m: null, games: gs.sort((a, b) => a.g - b.g), hk: 'r:' + rid, src });
  }
  items.sort((a, b) => b.t - a.t);
  const ends = { abandon: 'abandon', temps: 'temps écoulé', vie: 'points de vie à 0', commandant: 'dégâts de commandant', poison: 'poison', pioche: 'bibliothèque vide', autre: '', nul: 'nul' };
  const nOff = M.filter(m => inF(m, 1, true) && (m._junk || hidden.has('m:' + m.id))).length;
  for (const it of items) it.res = it.m ? it.m._res : (() => { const s = wl(it.games); return s.w > s.l ? 'W' : s.l > s.w ? 'L' : 'D'; })();
  const tot = wl(items), cur = use.length === 1 || (use.length > 1 && use.every(x => !x.mine && normName(x.name) === normName(use[0].name))) ? use[0] : null;
  const pick = srcs.length > 1 ? `<div class="ktools" role="group" aria-label="Historique de qui"><label class="pill${S.histP ? ' on' : ''}"><span>Joueur</span><select id="h-p">${[['', 'Toi'], ...srcs.filter((x, i) => !x.mine && srcs.findIndex(y => !y.mine && normName(y.name) === normName(x.name)) === i).map(x => [x.key, x.name]), ['*', 'Tout le groupe']].map(([v, t]) => `<option value="${esc(v)}"${v === S.histP ? ' selected' : ''}>${esc(t)}</option>`).join('')}</select></label></div>` : '';
  let h = vhead(cur && !cur.mine ? `L'historique de ${esc(cur.name)}` : all ? "L'historique du groupe" : 'Historique', `${plural(items.length, 'match')}${S.showHidden && !(cur && !cur.mine) ? ', non comptés compris' : ' comptés'} : ${tot.w} gagnés, ${tot.l} perdus.${cur && cur.mine ? ' Masque un match (partie contre un ami, test…) pour le retirer des statistiques.' : ' Seuls les matchs comptés de tes amis sont affichés ; eux seuls peuvent les masquer.'}`);
  h += pick;
  if (!items.length) return h + empty('Aucun match pour ce choix.');
  if (cur && cur.mine) h += `<details class="box" id="h-set"${S.setOpen ? ' open' : ''}><summary>Parties non comptées${nOff ? ` (${plural(nOff, 'match')})` : ''}</summary>
    <p class="note">Ne sont pas comptés dans tes stats : les matchs sans jeu (moins de 3 minutes, ou fini en 2 tours sans presque rien jouer), tes abandons rapides en partie normale, les decks cochés ci-dessous, et les matchs que tu masques toi-même.</p>
    <div class="row"><label class="pill"><span>Abandons rapides</span><select id="h-quick">${[[0, 'toujours comptés'], [1, 'non comptés avant le tour 2'], [2, 'non comptés avant le tour 3'], [3, 'non comptés avant le tour 4'], [4, 'non comptés avant le tour 5']].map(([v, t]) => `<option value="${v}"${v === QUICK ? ' selected' : ''}>${t}</option>`).join('')}</select></label><span class="note">En partie normale (non classée), quand tu abandonnes tôt (deck en test, erreur de jeu), la manche ne fausse pas tes stats. Les parties classées et les abandons de l’adversaire comptent toujours.</span></div>
    ${DECKNAMES.length ? `<div class="row"><span class="note">Noms de deck ignorés :</span>${DECKNAMES.map(d => `<label class="chk"><input type="checkbox" data-igdeck="${esc(d)}"${IGN.has(d) ? ' checked' : ''}> ${esc(d)}</label>`).join('')}</div>` : ''}
  </details>
  <div class="row" style="margin-bottom:4px"><label class="chk"><input type="checkbox" id="h-hid"${S.showHidden ? ' checked' : ''}> Afficher aussi les matchs non comptés</label></div>`;
  let day = '';
  for (const it of items.slice(0, S.histN)) {
    const d = new Date(it.t).toLocaleDateString('fr-FR', { weekday: 'long', day: 'numeric', month: 'long', year: 'numeric' });
    if (d !== day) { h += `<h3 class="day">${esc(d.charAt(0).toUpperCase() + d.slice(1))}</h3>`; day = d; }
    const m = it.m, g0 = it.games[0] || {}, res = it.res;
    const opp = m ? (m._opp || '?') : (g0.opp || '?');
    const oppCmd = (it.games.find(g => g.oppCmd) || {}).oppCmd || '';
    const deck = m ? m._deck : g0.deck;
    const sc = (m && fmtScore(m.score)) || (it.games.length ? `${it.games.filter(isW).length}–${it.games.filter(g => g.res === 'L').length}` : '');
    const rd = m ? ratingDelta(m) : null;
    const src = it.src, isHid = src.hidden.has(it.hk);
    const junk = m ? m._junk : (it.games.length && it.games.every(g => g._junk) ? it.games[0]._junk : '');
    const tag = junk ? `<span class="tag off">non compté : ${junk === 'deck' ? 'deck ignoré' : junk === 'rapide' ? 'abandon rapide' : 'partie sans jeu'}</span>` : isHid ? '<span class="tag off">masqué</span>' : '';
    const btn = !src.mine ? '' : junk ? `<button class="ghost" data-keep="${esc(it.hk)}">Compter quand même</button>` : KEEP.has(it.hk) ? `<button class="ghost" data-unkeep="${esc(it.hk)}">Ne plus compter</button>` : `<button class="ghost" data-hide="${esc(it.hk)}">${isHid ? 'Réafficher' : 'Masquer'}</button>`;
    const dur = m && m._dur != null ? (m._dur < 60 ? Math.round(m._dur) + ' s' : Math.round(m._dur / 60) + ' min') : '';
    let gh = '';
    for (const gx of it.games) {
      const g = gx.raw ? Object.assign({}, gx, gx.raw) : gx; // l'historique garde les noms lus dans le replay
      const v = Object.entries(g.cards || {});
      const chips = (arr, cls) => arr.map(([n, t]) => `<span class="${cls || ''}"${chipAttr(n)}>${esc(n)}${t != null ? ` <small>T${t}</small>` : ''}</span>`).join('');
      gh += `<details class="game${g._junk && !junk ? ' hid' : ''}"><summary><span class="r ${g.res || ''}" title="${esc(RW[g.res] || 'Résultat inconnu')}">${RL(g.res)}</span><b>Manche ${g.g}</b><span>${g.play === 'play' ? 'on the play' : g.play === 'draw' ? 'on the draw' : '?'}</span><span>${g.turns ? rnd(g.turns) + ' tours' : '? tours'}</span>${g.mull ? `<span>${plural(g.mull, 'mulligan')}</span>` : ''}${g.openLands != null ? `<span>${plural(g.openLands, 'terrain')} en main</span>` : ''}${g.end && ends[g.end] ? `<span>${ends[g.end]}</span>` : ''}${g.dur ? `<span>${Math.round(g.dur / 60)} min</span>` : ''}${g._junk && !junk ? `<span class="tag off">manche non comptée : ${g._junk === 'rapide' ? 'abandon rapide' : 'sans jeu'}</span>` : ''}</summary>
        <div class="gbody">${(() => { const tl = timeline(g); return `${g.open && g.open.length ? `<p><b>Main de départ</b>${g.mull ? ` <small>après ${plural(g.mull, 'mulligan')}</small>` : ''}</p><div class="hand${g.open.some(n => imgUrl(n)) ? ' img' : ''}">${g.open.map(handCard).join('')}</div>` : ''}${lifeSpark(g)}${tl ? `<p><b>Tour par tour</b></p>${tl}` : `<p><b>Piochées ensuite</b></p><div class="chips">${chips(v.filter(([, c]) => c.d > 0).sort((a, b) => a[1].d - b[1].d).map(([n, c]) => [n, rnd(c.d)])) || '<span class="none">aucune relevée</span>'}</div><p><b>Jouées</b></p><div class="chips">${chips(v.filter(([, c]) => c.p != null).sort((a, b) => a[1].p - b[1].p).map(([n, c]) => [n, rnd(c.p)]), 'p') || '<span class="none">aucune relevée</span>'}</div><p><b>Cartes de l'adversaire</b></p><div class="chips">${chips(Object.entries(g.oppCards || {}).sort((a, b) => (a[1].p || 0) - (b[1].p || 0)).map(([n, c]) => [n, c.p != null ? rnd(c.p) : null]), 'o') || '<span class="none">aucune relevée</span>'}</div>`}`; })()}
        </div></details>`;
    }
    if (!it.games.length) gh = `<p class="note gnone">${m && m.replayId && src.rp.has(safeId('r-' + m.replayId)) ? 'Aucune manche jouée dans ce replay.' : `Pas de replay pour ce match (trop ancien ou supprimé sur endstep)${junk || isHid ? '' : ' : seul le résultat est compté'}.`}</p>`;
    h += `<div class="match${isHid || junk ? ' hid' : ''}"><div class="mres"><span class="r ${res || ''}" title="${esc(RW[res] || 'Résultat inconnu')}">${RL(res)}</span>${sc ? `<small>${esc(sc)}</small>` : ''}</div>
      <div class="mwho"><div class="mw1">${oppCmd ? cmdThumb(oppCmd, 'lg') : ''}<div><div>${!src.mine ? `<span class="who opp">${esc(src.name)}</span> contre ` : all ? `${whoTag('me')} contre ` : ''}<b>${esc(opp)}</b>${oppCmd ? ` <span class="oc">avec ${esc(oppCmd)}</span>${cmdPips(oppCmd)}` : ''}${tag}</div>
      <div class="meta"><span>${esc(deck || '')}</span>${m && m.deckName && m.deckName !== deck ? `<span>deck «\u00a0${esc(m.deckName)}\u00a0»</span>` : ''}${m && m.stakes ? `<span>${m.stakes === 'ranked' ? 'classé' : 'non classé'}</span>` : ''}${rd != null ? `<span class="${rd >= 0 ? 'up' : 'dn'}">${rd >= 0 ? '+' : '−'}${Math.abs(Math.round(rd))} au classement</span>` : ''}<span>${new Date(it.t).toLocaleTimeString('fr-FR', { hour: '2-digit', minute: '2-digit' })}</span>${dur ? `<span>${dur}</span>` : ''}</div></div></div></div>
      <div class="mact">${btn}</div><div class="games">${gh}</div></div>`;
  }
  if (items.length > S.histN) h += `<div class="row"><button id="h-more">Afficher plus</button></div>`;
  return h;
}

/* ---------- import ---------- */
function bookmarklet() {(async () => {
  const D = document;
  if (!/(^|\.)endstep\.cc$/.test(location.hostname)) { alert('Ouvre endstep.cc (connecté à ton compte), puis clique de nouveau sur ce favori.'); return; }
  const old = D.getElementById('es-trk'); if (old) old.remove();
  const box = D.createElement('div'); box.id = 'es-trk';
  box.style.cssText = 'position:fixed;z-index:2147483647;right:16px;bottom:16px;width:min(380px,calc(100vw - 32px));background:#2e2156;color:#f4f0ff;font:15px/1.45 system-ui,sans-serif;padding:16px 18px;border-radius:14px;box-shadow:0 12px 40px rgba(0,0,0,.45)';
  const say = (t, btns) => { box.textContent = ''; const p = D.createElement('div'); p.textContent = t; box.append(p); for (const b of (btns || [])) { const e = D.createElement('button'); e.textContent = b[0]; e.style.cssText = 'margin:12px 8px 0 0;padding:10px 14px;border-radius:10px;font:600 15px system-ui,sans-serif;cursor:pointer;' + (b[2] ? 'background:#f4f0ff;color:#2e2156;border:0' : 'background:transparent;color:#f4f0ff;border:1px solid #8f84c4'); e.onclick = b[1]; box.append(e); } };
  D.body.append(box); say('Tracker : lecture de ton historique…');
  const api = async (p, bin, auth) => { const o = { credentials: 'include', headers: auth ? { Authorization: 'Bearer cookie-session' } : {} }; let r = await fetch('/api' + p, o); if (r.status === 401) { await fetch('/api/auth/refresh', { method: 'POST', credentials: 'include', headers: { 'Content-Type': 'application/json' }, body: '{}' }); r = await fetch('/api' + p, o); } if (r.status === 401) throw new Error('connecte-toi à endstep, puis recommence.'); if (!r.ok) throw new Error('erreur ' + r.status + ' sur ' + p); return bin ? r.arrayBuffer() : r.json(); };
  const all = async (p, key, auth) => { const out = []; let c = null; for (let i = 0; i < 80; i++) { const q = new URLSearchParams({ limit: '25' }); if (c) q.set('before', c); const j = await api(p + '?' + q, 0, auth); const a = j && j[key]; if (Array.isArray(a)) out.push(...a); c = j && j.nextCursor; if (!c || !a || !a.length) break; } return out; };
  const b64 = buf => { const u = new Uint8Array(buf); let s = ''; for (let i = 0; i < u.length; i += 32768) s += String.fromCharCode.apply(null, u.subarray(i, i + 32768)); return btoa(s); };
  const fp = __FP__, kn = new Set('__KNOWN__'.match(/.{5}/g) || []);
  const cardImgs = async bufs => {
    if (1) return [];
    let sent = {}; try { sent = JSON.parse(localStorage.getItem('estk-img') || '{}') || {}; } catch (e) { }
    const HID = /^(hidden|face[- ]?down|unknown) card$/i, seen = new Map();
    const walk = (o, t) => {
      if (Array.isArray(o)) { for (const x of o) if (x && typeof x === 'object') walk(x, t); return; }
      const nm = o.name;
      if (typeof nm === 'string' && o.id != null && ('types' in o || 'typeLine' in o || 'manaCost' in o || 'cmc' in o)) {
        const k = nm.trim(), ty = [].concat(o.types == null ? (o.typeLine || '') : o.types).join(' ');
        if (k && k.length < 150 && !HID.test(k) && o.isToken !== true && o.token !== true && !/\btoken\b/i.test(ty) && !/\btoken$/i.test(k) && !/\b(emblem|dungeon)\b/i.test(ty) && (seen.has(k) ? seen.get(k) : -1) < t) seen.set(k, t);
      }
      for (const key in o) { const v = o[key]; if (v && typeof v === 'object') walk(v, t); }
    };
    for (const [buf, t] of bufs) {
      const u = new Uint8Array(buf); if (u[0] !== 31 || u[1] !== 139) continue;
      try { const txt = await new Response(new Blob([u]).stream().pipeThrough(new DecompressionStream('gzip'))).text(); for (const line of txt.split('\n')) if (line) { try { walk(JSON.parse(line), t); } catch (e) { } } } catch (e) { }
    }
    const want = [...seen].filter(([k]) => { const f = fp(k); return !kn.has(f) && !((sent[f] || 0) >= 2); }).sort((a, b) => b[1] - a[1]).slice(0, 150).map(x => x[0]);
    if (!want.length) return [];
    say('Tracker : recherche des images de ' + want.length + ' cartes…');
    const key = s => s.toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g, '').trim(), urls = [];
    for (let i = 0; i < want.length; i += 75) {
      const part = want.slice(i, i + 75); let j = null;
      try { const r = await fetch('https://api.scryfall.com/cards/collection', { method: 'POST', headers: { 'Content-Type': 'application/json', Accept: 'application/json' }, body: JSON.stringify({ identifiers: part.map(x => ({ name: x.split(' // ')[0] })) }) }); if (r.ok) j = await r.json(); } catch (e) { }
      if (!j) break;
      const by = new Map();
      for (const c of (j.data || [])) for (const f of [c].concat(c.card_faces || [])) if (f && f.name && !by.has(key(f.name))) by.set(key(f.name), c);
      for (const x of part) {
        const k0 = key(x.split(' // ')[0]), c = by.get(key(x)) || by.get(k0), fs = (c && c.card_faces) || [];
        const face = fs.find(f => key(f.name) === k0 && f.image_uris) || fs.find(f => f.image_uris);
        const u = c && ((c.image_uris && c.image_uris.normal) || (face && face.image_uris.normal));
        if (u && /^https:\/\/cards\.scryfall\.io\//.test(u)) urls.push([x, u]); else sent[fp(x)] = 9;
      }
      await new Promise(r => setTimeout(r, 150));
    }
    const out = [], tot = urls.length; let k = 0;
    const load = u => new Promise((ok, ko) => { const im = new Image(); im.crossOrigin = 'anonymous'; im.onload = () => ok(im); im.onerror = () => ko(new Error('image')); im.src = u; });
    const enc = (cv, t, qq) => new Promise(ok => cv.toBlob(ok, t, qq));
    const iw = async () => { while (urls.length) { const [x, u] = urls.shift(); try { const im = await load(u), cv = D.createElement('canvas'); cv.width = 244; cv.height = 340; const cx = cv.getContext('2d'); cx.imageSmoothingQuality = 'high'; cx.drawImage(im, 0, 0, 244, 340); let bl = await enc(cv, 'image/webp', 0.8); if (!bl || bl.type !== 'image/webp') bl = await enc(cv, 'image/jpeg', 0.85); if (bl && bl.size < 300000) { out.push({ n: x, t: bl.type, b: b64(await bl.arrayBuffer()) }); sent[fp(x)] = (sent[fp(x)] || 0) + 1; } } catch (e) { } say('Tracker : images des cartes ' + (++k) + ' / ' + tot + '…'); } };
    await Promise.all([iw(), iw(), iw(), iw()]);
    try { localStorage.setItem('estk-img', JSON.stringify(sent)); } catch (e) { }
    return out;
  };
  try {
    let matches = []; try { matches = await all('/me/matches', 'matches', 1); } catch (e) { matches = []; }
    let reps = []; try { reps = await all('/me/replays', 'replays', 0); } catch (e) { reps = []; }
    if (!matches.length && !reps.length) throw new Error('aucun match trouvé. Es-tu bien connecté à endstep ?');
    const files = [], bufs = []; let n = 0; const q = reps.slice();
    const work = async () => { while (q.length) { const r = q.shift(); try { const buf = await api('/replays/' + encodeURIComponent(r.id) + '/file', 1, 0); files.push({ meta: r, b64: b64(buf) }); bufs.push([buf, Date.parse(r.startedAt || r.createdAt || '') || 0]); } catch (e) { files.push({ meta: r, err: String((e && e.message) || e) }); } say('Tracker : replays ' + (++n) + ' / ' + reps.length + '…'); } };
    await Promise.all([work(), work(), work()]);
    let imgs = []; try { imgs = await cardImgs(bufs); } catch (e) { imgs = []; }
    const txt = 'ESTRACKER1:' + JSON.stringify({ v: 2, at: new Date().toISOString(), matches: matches, replays: files, imgs: imgs });
    const sum = matches.length + ' matchs et ' + files.filter(f => f.b64).length + ' replays récupérés' + (imgs.length ? ', avec ' + imgs.length + ' images de cartes' : '') + '.';
    const done = ' Copié ! Dans le tracker, clique dans la zone de collage puis appuie sur Ctrl+V (Cmd+V sur Mac).';
    const open = () => { window.open('__TRACKER_URL__#importer', 'es-tracker'); };
    const dl = () => { const a = D.createElement('a'); a.href = URL.createObjectURL(new Blob([txt], { type: 'application/json' })); a.download = 'endstep-tracker-' + new Date().toISOString().slice(0, 10) + '.json'; D.body.append(a); a.click(); a.remove(); };
    const copy = async () => { try { await navigator.clipboard.writeText(txt); say(sum + done, [['Ouvrir le tracker', open, 1], ['Fermer', () => box.remove()]]); } catch (e) { say('La copie a été refusée. Télécharge le fichier, puis dépose-le dans le tracker.', [['Télécharger', dl, 1], ['Fermer', () => box.remove()]]); } };
    try { await navigator.clipboard.writeText(txt); say(sum + done, [['Ouvrir le tracker', open, 1], ['Fermer', () => box.remove()]]); } catch (e) { say(sum, [['Copier pour le tracker', copy, 1], ['Télécharger', dl]]); }
  } catch (e) { say('Tracker : ' + ((e && e.message) || e), [['Fermer', () => box.remove()]]); }
})();}
// le favori embarque les empreintes des cartes dont le tracker a déjà l'image (recalculé à chaque affichage de l'onglet Importer)
const knownFp = () => [...new Set([...IMG_S.keys(), ...IMG_D.keys()].map(fp))].join('');
const bmUrl = () => 'javascript:' + encodeURIComponent('(' + bookmarklet.toString().replace('__TRACKER_URL__', () => TRACKER_URL).replace('__FP__', () => fp.toString()).replace('__KNOWN__', () => knownFp()) + ')()');

function b64u8(s) { const b = atob(s); const u = new Uint8Array(b.length); for (let i = 0; i < b.length; i++) u[i] = b.charCodeAt(i); return u; }
function hash(s) { let h = 5381; for (let i = 0; i < s.length; i++) h = ((h << 5) + h + s.charCodeAt(i)) >>> 0; return h.toString(36); }
function normMatch(m) {
  const o = {};
  const keep = ['id', 'createdAt', 'endedAt', 'result', 'score', 'formatId', 'stakes', 'deckName', 'deckId', 'replayId', 'ratingAfter', 'ratingDelta', 'rankedScoreAfter', 'rankedScoreDelta', 'gamesPlayed', 'endReason', 'reason'];
  for (const [k, v] of Object.entries(m)) {
    if (v != null && typeof v === 'object') { if (k === 'score') o.score = JSON.stringify(v).slice(0, 120); continue; }
    if (keep.includes(k) || (k.length <= 24 && (typeof v !== 'string' || v.length <= 48))) o[k] = v;
  }
  const opps = (Array.isArray(m.opponents) && m.opponents.length ? m.opponents : (m.opponent ? [m.opponent] : [])).map(x => x && (typeof x === 'string' ? x : (x.username || x.name))).filter(Boolean);
  o.opps = opps; return o;
}
// l'espace de données du joueur : la racine pour le propriétaire du tracker, p/<son id>/ pour un ami
const col = n => S.db.collection(S.pfx + n);
function savePrefs(patch) { return write(col('meta').doc('prefs'), Object.assign({ ignoreDecks: [...IGN], keep: [...KEEP], quick: QUICK, quickV: 2 }, patch)); }
async function write(ref, data) {
  for (let i = 0; ; i++) {
    try { return await ref.set(data); }
    catch (e) { const c = e && e.code; if ((c === 'resource_exhausted' || c === 'unavailable') && i < 6) { await new Promise(r => setTimeout(r, 400 * 2 ** i + Math.random() * 300)); continue; } throw e; }
  }
}
function log(html) { const el = $('imp-log'); el.hidden = false; el.innerHTML = html; }
function repDoc(id, meta, p, src) {
  return { v: 2, pv: PV, id, src, mid: meta && meta.matchId != null ? String(meta.matchId) : null, at: (meta && meta.startedAt) || p.header.recordedAt || null, rec: p.header.recordedAt || null, fmt: p.header.formatId || (meta && meta.formatId) || '', me: p.header.me, opp: p.header.opp, bot: p.header.oppBot || !!(meta && Array.isArray(meta.players) && meta.players.some(x => x.isBot && x.seat !== meta.seat)), games: p.games };
}
const nameOf = (res, p) => { const n = p && p.header && p.header.me; if (n) res.names[n] = (res.names[n] || 0) + 1; };
// un ami s'inscrit dans le groupe (p/<son id>) : son nom endstep et l'heure de sa synchro, pour que les autres rechargent ses parties
async function register(name) {
  if (S.owner) return true;
  if (!S.uid) { S.denied = true; return false; }
  try { await write(S.db.doc('p/' + S.uid), { name: String(name || S.me || '').slice(0, 80), at: new Date().toISOString() }); S.denied = false; return true; }
  catch (e) { if (e && ['invalid_argument', 'not_granted', 'revoked'].includes(e.code)) { S.denied = true; render(); return false; } throw e; }
}
const ownerName = () => { const o = S.others.get(''); return (o && o.set && o.set.me) || ''; };
const askEdit = () => `Demande à ${ownerName() ? esc(ownerName()) : 'la personne qui t’a partagé le tracker'} d’ajouter ton adresse Google au groupe.`;
const deniedMsg = () => `<span class="neg">Ton accès te permet de voir les stats du groupe, mais pas d’y ajouter tes parties.</span> ${askEdit()} Ensuite, rouvre endstep.`;
// images des nouvelles cartes envoyées par le favori : enregistrées comme fichiers du tracker, notées dans meta/img
async function saveImgs(list) {
  return { added: 0 };
  const ok = list.filter(x => x && typeof x.n === 'string' && x.n.trim() && x.n.length <= 150 && !hiddenCard(x.n) && /^image\/(webp|jpeg)$/.test(x.t) && typeof x.b === 'string' && x.b.length > 100 && x.b.length < 600000 && !imgUrl(x.n));
  const seen = new Set(), todo = ok.filter(x => { const k = normName(x.n); if (seen.has(k)) return false; seen.add(k); return true; });
  if (!todo.length) return { added: 0 };
  const assets = window.claude ? await window.claude.use('assets').catch(() => null) : null;
  if (!assets) return { added: 0, denied: todo.length };
  const ref = col('meta').doc('img'), map = Object.assign({}, (S.meta.img && S.meta.img.m) || {});
  let added = 0, done = 0, dirty = 0, stop = null;
  const N = todo.length;
  const worker = async () => {
    while (todo.length && !stop) {
      const x = todo.shift();
      try {
        const r = await assets.upload(new Blob([b64u8(x.b)], { type: x.t }));
        if (r && typeof r.id === 'string' && ASSET_ID.test(r.id)) { map[x.n.trim()] = r.id; added++; dirty++; }
      } catch (e) { if (e && /quota|exhausted|limit|denied|not_granted/i.test(String(e.code || '') + ' ' + String(e.message || ''))) stop = e; }
      log(`Images des nouvelles cartes : ${++done} / ${N}…`);
      if (dirty >= 20) { dirty = 0; await write(ref, { v: 1, m: map }).catch(() => { }); }
    }
  };
  await Promise.all([worker(), worker(), worker()]);
  if (added) await write(ref, { v: 1, m: map });
  return { added, stop };
}
async function importAll(bundle, files) {
  if (!S.db) return toast('Les données ne sont pas accessibles pour le moment.');
  if (S.importing) return toast('Un import est déjà en cours.');
  S.importing = true; saveSnap();
  const res = { m: 0, r: 0, g: 0, gr: 0, skip: 0, err: [], names: {}, img: null }; let probe = null;
  try {
    // un ami s'inscrit d'abord dans le groupe : c'est aussi ce qui vérifie qu'il a le droit d'y ajouter ses parties
    if (!S.owner && !(await register())) { log(deniedMsg()); return; }
    if (bundle && Array.isArray(bundle.matches) && bundle.matches.length) {
      log('Enregistrement de ton historique de matchs…');
      const byMon = new Map();
      for (const raw of bundle.matches) { if (!raw || raw.id == null) continue; const m = normMatch(raw); const mon = String(m.createdAt || m.endedAt || '').slice(0, 10) || 'inconnu'; if (!byMon.has(mon)) byMon.set(mon, []); byMon.get(mon).push(m); }
      for (const [mon, list] of byMon) {
        const id = safeId(mon); const prev = (S.mb.get(id) || {}).items || {}; const items = Object.assign({}, prev); let ch = false;
        for (const m of list) { const k = safeId(m.id); if (!prev[k]) res.m++; if (JSON.stringify(prev[k]) !== JSON.stringify(m)) { items[k] = m; ch = true; } }
        if (ch) await write(col('mb').doc(id), { items });
      }
    }
    const reps = (bundle && Array.isArray(bundle.replays)) ? bundle.replays : [];
    const todo = [];
    for (const r of reps) {
      const id = safeId('r-' + ((r.meta && r.meta.id) || hash(String(r.b64 || '').slice(0, 2000))));
      const ex = S.rp.get(id); if (ex && ex.pv === PV) { res.skip++; continue; }
      if (ex) r._re = true;
      if (!r.b64) { res.err.push(`Replay du ${(r.meta && r.meta.startedAt || '').slice(0, 10)} : ${r.err || 'non téléchargé'}`); continue; }
      todo.push([id, r]);
    }
    let done = 0;
    const worker = async () => {
      while (todo.length) {
        const [id, r] = todo.shift();
        try { const p = await ESParser.parseBytes(b64u8(r.b64), r.meta || {}); probe = p.probe; nameOf(res, p); await write(col('rp').doc(id), repDoc(id, r.meta, p, 'bm')); res.r++; if (r._re) res.gr += p.games.length; else res.g += p.games.length; }
        catch (e) { if (e && e.code === 'quota_exceeded') throw e; res.err.push(`Replay du ${(r.meta && r.meta.startedAt || '').slice(0, 10)} : ${e.message || e.code || e}`); }
        log(`Lecture des replays : ${++done} / ${done + todo.length}…`);
      }
    };
    if (todo.length) { log(`Lecture des replays : 0 / ${todo.length}…`); await Promise.all([worker(), worker(), worker()]); }
    for (const f of (files || [])) {
      log(`Lecture de ${esc(f.name)}…`);
      try { const u8 = new Uint8Array(await f.arrayBuffer()); const p = await ESParser.parseBytes(u8, {}); probe = p.probe; nameOf(res, p); const id = safeId('f-' + hash((p.header.recordedAt || f.name) + '|' + p.header.opp)); await write(col('rp').doc(id), repDoc(id, null, p, 'file')); res.r++; res.g += p.games.length; }
      catch (e) { res.err.push(`${f.name} : ${e.message || e}`); }
    }
    if (bundle && Array.isArray(bundle.imgs) && bundle.imgs.length) { try { res.img = await saveImgs(bundle.imgs); } catch (e) { res.img = { added: 0, stop: e }; } }
    if (probe) await write(col('meta').doc('probe'), { pv: PV, at: new Date().toISOString(), probe: JSON.parse(JSON.stringify(probe)) }).catch(() => { });
    await write(col('meta').doc('sync'), { at: new Date().toISOString(), m: res.m, r: res.r, g: res.g, gr: res.gr, skip: res.skip, err: res.err.slice(0, 20) }).catch(() => { });
    if (!S.owner) await register(Object.entries(res.names).sort((a, b) => b[1] - a[1]).map(x => x[0])[0]).catch(() => { });
    const parts = [];
    if (res.m || res.g) parts.push(`${plural(res.m, 'nouveau match', 'nouveaux matchs')}, ${plural(res.g, 'nouvelle partie analysée', 'nouvelles parties analysées')}`);
    if (res.gr) parts.push(`${plural(res.gr, 'partie relue', 'parties relues')} avec la lecture améliorée`);
    if (res.img && res.img.added) parts.push(plural(res.img.added, 'image de carte ajoutée', 'images de cartes ajoutées'));
    const oldBm = bundle && bundle.v === 1;
    const imgNote = oldBm ? `<br><b>Ton favori ⇪ Tracker est l’ancienne version.</b> Remplace-le par le nouveau (étapes ci-dessous : glisse le bouton dans ta barre, puis supprime l’ancien) pour que les nouvelles cartes aient leur image.`
      : res.img && res.img.denied ? `<br><span class="neg">Les images de ${plural(res.img.denied, 'nouvelle carte', 'nouvelles cartes')} n’ont pas été enregistrées : il faut l’accès « Peut modifier ».</span>`
      : res.img && res.img.stop ? `<br><span class="neg">Une partie des images n’a pas pu être enregistrée.</span>` : '';
    log(`<b>Import terminé.</b> ${parts.length ? parts.join(' ; ') + '.' : 'Tout était déjà à jour : aucune nouvelle partie.'}${res.err.length ? `<br><span class="neg">${plural(res.err.length, 'replay')} non lu${res.err.length > 1 ? 's' : ''} :</span> ${res.err.slice(0, 5).map(esc).join(' · ')}` : ''}${imgNote} <a href="#cartes">Voir les stats</a>`);
    if (oldBm) $('setup').open = true;
    toast('Import terminé');
    // de nouvelles parties : direction l'onglet Deckbuilding, qui montre ce qu'elles ont changé pour ton deck
    if (res.g && !oldBm) setTimeout(() => { S.fresh = true; if (location.hash !== '#deck') location.hash = 'deck'; else render(); }, 1800);
  } catch (e) {
    log(`<span class="neg">L'import s'est arrêté : ${esc(e && (e.code === 'quota_exceeded' ? 'la base de données est pleine' : e.message || e.code) || 'erreur inconnue')}.</span> Ce qui était déjà enregistré est conservé ; tu peux recommencer.`);
  } finally { S.importing = false; }
}
function onText(t) {
  t = (t || '').trim();
  if (!t.startsWith('ESTRACKER1:')) { if (t) toast("Ce n'est pas un export du favori ⇪ Tracker."); return; }
  let b; try { b = JSON.parse(t.slice(11)); } catch { return toast('Export illisible : recommence depuis endstep.'); }
  importAll(b, []);
}
async function onFiles(list) {
  const files = [...list]; const reps = [];
  for (const f of files) {
    if (/\.json$/i.test(f.name) || f.type === 'application/json') { try { onText(await f.text()); } catch { toast('Fichier illisible'); } }
    else reps.push(f);
  }
  if (reps.length) importAll(null, reps);
}

/* ---------- exports ---------- */
async function saveCsv(name, rows) {
  const csv = '﻿' + rows.map(r => r.map(c => { const s = String(c ?? ''); return /[;"\n]/.test(s) ? '"' + s.replace(/"/g, '""') + '"' : s; }).join(';')).join('\r\n');
  const dl = window.claude ? await window.claude.use('downloads') : null;
  if (dl) { try { await dl.save({ filename: name, data: csv }); toast('Fichier enregistré'); return; } catch (e) { if (e && e.code === 'declined') return; } }
  try { await navigator.clipboard.writeText(csv); toast('Tableau copié : colle-le dans ton tableur'); } catch { toast("L'export n'est pas possible ici"); }
}
// sauvegarde complète (propriétaire) : relit toutes les données du groupe depuis la base
async function backupAll() {
  if (!S.db || !S.owner) return;
  toast('Préparation de la sauvegarde…');
  const grab = async path => { try { const s = await S.db.collection(path).get(); return Object.fromEntries(s.docs.map(d => [d.id, d.data()])); } catch { return {}; } };
  const out = { tracker: 'endstep', at: new Date().toISOString(), root: {}, players: {} };
  for (const n of ['mb', 'rp', 'meta']) out.root[n] = await grab(n);
  out.registry = await grab('p');
  for (const id of Object.keys(out.registry)) { const o = {}; for (const n of ['mb', 'rp', 'meta']) o[n] = await grab('p/' + id + '/' + n); out.players[id] = o; }
  const name = 'sauvegarde-tracker-' + out.at.slice(0, 10) + '.json', data = JSON.stringify(out);
  const dl = window.claude ? await window.claude.use('downloads') : null;
  if (dl) { try { await dl.save({ filename: name, data }); toast('Sauvegarde enregistrée'); return; } catch (e) { if (e && e.code === 'declined') return; } }
  toast("Le téléchargement n'est pas possible ici");
}
const n2 = v => v == null ? '' : String(Math.round(v * 1000) / 1000).replace('.', ',');
function csvGames() {
  const rows = [['date', 'match', 'manche', 'deck (commandant)', 'nom du deck endstep', 'adversaire', 'commandant adverse', 'mon commandant', 'résultat', 'position', 'tours', 'durée (s)', 'mulligans', 'mulligans adverses', 'terrains en main de départ', 'coût moyen main de départ', 'tour 1er lancement commandant', 'lancements commandant', 'fin', 'mode', 'format', 'classement après le match', 'cartes vues', 'cartes jouées']];
  for (const g of GF()) { const v = Object.values(g.cards || {}); rows.push([new Date(g._t).toISOString(), g.mid || g.rid, g.g, g.deck, (g.m && g.m.deckName) || '', g.opp, g.oppCmd, g.myCmd, g.res, g.play, rnd(g.turns), g.dur, g.mull, g.oppMull, g.openLands, n2(g.openCmc), g.cmdCasts && g.cmdCasts.length ? rnd(g.cmdCasts[0]) : '', (g.cmdCasts || []).length, g.end, g.stakes, g.fmt, g.m ? rating(g.m) : '', v.length, v.filter(c => c.p != null).length]); }
  saveCsv('parties-endstep.csv', rows);
}
function csvCards() {
  const rows = [['deck', 'carte', 'commandant', 'terrain', 'vue', 'part des parties (carte dans le deck)', 'winrate vue', 'pas vue', 'winrate pas vue', 'écart', 'p-value', 'main de départ', 'winrate main de départ', 'piochée', 'winrate piochée', 'jouée', 'winrate jouée', 'tour moyen vue', 'tour moyen jouée', 'restée en main']];
  const R = cmdRatings(RF());
  for (const deck of DECKS) { const Gd = GF().filter(g => g.deck === deck); if (!Gd.length) continue; for (const r of cardRows(Gd, R)) rows.push([deck, r.name, r.cmd ? 'oui' : '', r.land ? 'oui' : '', r.seen, n2(r.seenPct), n2(r.seenWr), r.notSeen, n2(r.notWr), n2(r.delta), n2(r.p), r.oh, n2(r.ohWr), r.gd, n2(r.gdWr), r.pl, n2(r.plWr), n2(r.td), n2(r.tp), n2(r.dead)]); }
  saveCsv('cartes-endstep.csv', rows);
}
function csvOpp() {
  const rows = [['carte adverse', 'parties', 'part des parties', 'mon winrate quand jouée', 'écart', 'tour moyen']];
  for (const r of oppRows(GF())) rows.push([r.name, r.n, n2(r.pct), n2(r.wr), n2(r.delta), n2(r.t)]);
  saveCsv('cartes-adverses-endstep.csv', rows);
}

function vImport() {
  const s = S.meta.sync;
  $('imp-last').innerHTML = s ? `Dernière synchro ${esc(new Date(s.at).toLocaleString('fr-FR', { dateStyle: 'medium', timeStyle: 'short' }))} · ${plural(M.length, 'match')} · ${plural(G.length, 'partie analysée', 'parties analysées')}.` : 'Aucune synchro pour l’instant. Commence par installer l’extension ci-dessous (une seule fois).';
  if (!s && !$('setup').dataset.init) { $('setup').open = true; $('setup').dataset.init = 1; }
  $('electron').hidden = !/Electron/i.test(navigator.userAgent);
  const p = S.meta.probe;
  $('grp').innerHTML = groupCard();
  $('diag').textContent = p ? JSON.stringify(p.probe && p.probe.extracted, null, 1) + '\n\n' + JSON.stringify({ evenements: p.probe && p.probe.events, actions: p.probe && p.probe.actions }, null, 1) : 'Pas encore de données.';
}

// l'objectif du groupe et la part de chacun : pour donner envie de synchroniser
function groupProgress(big) {
  const ps = PLAYERS.filter(p => p.n).sort((a, b) => b.n - a.n);
  if (!ps.length) return '';
  const tot = POOL.filter(g => !g._px).length, goal = [100, 250, 500, 1000, 2500, 5000, 10000].find(x => x > tot) || tot, now = Date.now(), top = Math.max(1, ps[0].n);
  const ago = at => { if (!at) return ''; const a = Math.floor((now - Date.parse(at)) / DAY); return `<span class="${a >= 3 ? 'neg' : ''}">synchro ${a <= 0 ? "aujourd'hui" : a === 1 ? 'hier' : `il y a ${a} jours`}</span>`; };
  const row = p => `<li><span class="gp-n">${esc(p.mine ? 'Toi' : p.name || 'Ami')}</span><span class="gp-b" aria-hidden="true"><i class="${p.mine ? 'me' : ''}" style="width:${(p.n / top * 100).toFixed(1)}%"></i></span><span class="gp-v">${plural(p.n, 'partie')}${p.at ? ' · ' + ago(p.at) : ''}</span></li>`;
  return `<div class="card gp"><div class="gp-h"><b>Objectif du groupe : ${tot} / ${goal} parties analysées</b><span class="note">encore ${goal - tot} pour l'étape suivante</span></div><div class="gp-bar" role="img" aria-label="${tot} parties sur ${goal}"><i style="width:${Math.min(100, tot / goal * 100).toFixed(1)}%"></i></div>${big ? `<ol class="gp-l">${ps.map(row).join('')}</ol><p class="note">Plus le groupe a de parties, plus les notes sont fiables : il faut environ 100 parties sur une carte pour ★★★★★ (30 pour ★★★). Endstep efface les replays au bout de quelques jours : synchronisez après chaque session.</p>` : `<p class="note">${ps.map(p => `${esc(p.mine ? 'Toi' : p.name || 'Ami')} : ${p.n}`).join(' · ')}. <a href="#importer">Voir le groupe</a></p>`}</div>`;
}
function groupCard() {
  const ps = PLAYERS.filter(p => p.n).sort((a, b) => (b.mine - a.mine) || b.n - a.n);
  const li = ps.map(p => `<li><b>${esc(p.name || (p.mine ? 'Toi' : 'Joueur sans nom'))}</b>${p.mine ? ' <span class="who me">toi</span>' : ''} · ${plural(p.n, 'partie')}${p.at ? ` · synchro du ${esc(new Date(p.at).toLocaleDateString('fr-FR', { day: 'numeric', month: 'short' }))}` : ''}</li>`).join('');
  let h = `<h3>Le groupe : ${plural(ps.length, 'joueur')}</h3>${groupProgress(1)}${ps.some(p => p.mine) ? '' : '<p>Tu n’as pas encore ajouté de parties.</p>'}<p class="note">Les onglets Cartes et Commandants réunissent les parties de tout le groupe, et une partie jouée entre deux membres n’y compte qu’une fois. L’Historique montre les matchs de chacun ; Mes decks, Mes résultats et Analyse ne montrent que tes parties.</p>`;
  if (S.owner) h += window.siteMembersHtml();
  else if (S.denied || S.canEdit === false) h += `<p class="neg">Ton accès te permet de voir les stats du groupe, mais pas d’y ajouter tes parties. ${askEdit()}</p>`;
  else h += `<p>Pour ajouter tes parties au groupe, installe l’extension ⇪ Tracker ci-dessous, puis ouvre endstep.</p>`;
  return h;
}

/* ---------- fiche d'une carte, en grand ---------- */
function openCard(name) {
  const d = $('dlg'); if (!d || !name) return;
  name = canon(name);
  const Gf = RF(), R = Gf.length ? cmdRatings(Gf) : null;
  const r = Gf.length ? cardStats(Gf, 'all', R).find(x => x.name === name) : null, hs = Gf.length ? handStats(handSides(Gf, 'all', R)).find(x => x.name === name) : null;
  const u = imgUrl(name), i = CINFO.get(name) || [], ty = typeFr(i[2]);
  $('dlg-body').innerHTML = `<div class="dc${u ? '' : ' noimg'}">${u ? `<div class="dc-pic"><img class="ci" src="${esc(u)}" alt="${esc(name)}"></div>` : ''}<div class="dc-main"><h2 id="dlg-t">${tailPips(name, costPips(name))}</h2>${(r && r.n) || (hs && hs.seen.n) ? cardFiche(r || stubRow(name), Gf, 0, hs) : `<p class="ff note">${esc(ty || '')}</p><p>${r && r.seen ? `Vue ${plural(r.seen, 'fois', 'fois')} chez un adversaire sans être jouée` : 'Pas encore jouée'} dans les parties choisies (filtres en haut de la page).</p>`}</div></div>`;
  hidePv();
  if (!d.open) { try { d.showModal(); } catch { d.setAttribute('open', ''); } }
  d.scrollTop = 0;
}
// ouvre la fiche du deck d'un commandant (onglet Commandants), ou l'onglet Mes decks pour un de tes decks
function openDeck(cmd) {
  const sel = `details.od[data-od="${CSS.escape(cmd)}"]`;
  if (document.querySelector(sel)) {
    S.openDecks.add(cmd); render();
    setTimeout(() => { const d = document.querySelector(sel); if (d) d.scrollIntoView({ block: 'start', behavior: matchMedia('(prefers-reduced-motion: reduce)').matches ? 'auto' : 'smooth' }); }, 80);
  } else if (DECKS.includes(cmd)) { S.f.deck = cmd; saveF(); location.hash = 'mesdecks'; }
  else toast('Pas de fiche détaillée pour ce commandant.');
}
// aperçu d'une carte au survol (souris seulement)
const pvEl = $('pv'), pvImg = pvEl && pvEl.querySelector('img'), finePtr = window.matchMedia ? matchMedia('(hover: hover) and (pointer: fine)') : null;
let pvCur = '';
function hidePv() { if (pvEl && !pvEl.hidden) pvEl.hidden = true; pvCur = ''; }
document.addEventListener('mousemove', e => {
  if (!pvEl || !finePtr || !finePtr.matches) return;
  const t = e.target && e.target.closest ? e.target.closest('[data-pv]') : null;
  if (!t || $('dlg').open) return hidePv();
  const u = imgUrl(t.dataset.pv); if (!u) return hidePv();
  if (pvCur !== u) { pvCur = u; pvImg.src = u; }
  const W = 250, H = 349, m = 22;
  let x = e.clientX + m; if (x + W > innerWidth - 8) x = e.clientX - m - W;
  const y = Math.max(8, Math.min(innerHeight - H - 8, e.clientY - H / 2));
  pvEl.style.transform = `translate(${Math.round(Math.max(8, x))}px,${Math.round(y)}px)`; pvEl.hidden = false;
}, { passive: true });
addEventListener('scroll', hidePv, { passive: true });
document.documentElement.addEventListener('mouseleave', hidePv);
// image introuvable : on garde la place, sans icône d'image cassée
document.addEventListener('error', e => { const t = e.target; if (t && t.tagName === 'IMG' && (t.closest('.th') || t.classList.contains('ci'))) { t.classList.add('broken'); const th = t.closest('.th'); if (th) th.classList.add('ph'); if (t === pvImg) hidePv(); } }, true);

/* ---------- rendu ---------- */
const VIEWS = { importer: null, cartes: vCards, adversaires: vAdv, deck: vDeck, mesdecks: vCartes, apercu: vApercu, analyse: vAnalyse, historique: vHist };
function fillFilters() {
  const opt = (v, t, cur) => `<option value="${esc(v)}"${v === cur ? ' selected' : ''}>${esc(t)}</option>`;
  $('f-deck').innerHTML = opt('', 'Tous les decks', S.f.deck) + DECKS.map(d => opt(d, d, S.f.deck)).join('');
  $('f-fmt').innerHTML = opt('', 'Tous les formats', S.f.fmt) + FMTS.map(f => opt(f, fmtLabel(f), S.f.fmt)).join('');
  $('f-period').value = S.f.period; $('f-mode').value = S.f.mode; $('f-bots').checked = !!S.f.bots;
  const df = fmtDefault(), on = { 'p-deck': !!S.f.deck, 'p-period': S.f.period !== 'all', 'p-mode': S.f.mode !== 'all', 'p-fmt': S.f.fmt !== df, 'p-bots': !!S.f.bots };
  for (const [id, v] of Object.entries(on)) $(id).classList.toggle('on', v);
  $('f-reset').hidden = !Object.values(on).some(Boolean);
  // noms proposés par la recherche de carte
  QN = [...CINFO.keys()].filter(n => !hiddenCard(n) && !CANON.has(n)).sort((a, b) => a.localeCompare(b)); QS = null;
  if (qc && document.activeElement === qc && qc.value) qShow();
}
const fmtDefault = () => FMTS.find(f => /duel/i.test(f)) || '';
function findCard(v) {
  const q = normName(v); if (!q) return null;
  const names = [...CINFO.keys()].filter(n => !hiddenCard(n)), exact = names.find(n => normName(n) === q);
  if (exact) return canon(exact);
  const part = [...new Set(names.filter(n => normName(n).includes(q)).map(canon))];
  return part.length === 1 ? part[0] : null;
}
let raf = 0;
function render() { cancelAnimationFrame(raf); raf = requestAnimationFrame(renderNow); }
function renderNow() {
  const sy = S.meta.sync; $('sync').textContent = sy && sy.at ? 'Dernière synchro : ' + new Date(sy.at).toLocaleString('fr-FR', { day: 'numeric', month: 'short', hour: '2-digit', minute: '2-digit' }) : '';
  const h = location.hash.slice(1);
  const v = h in VIEWS ? h : (M.length || G.length || POOL.length ? 'cartes' : 'importer');
  for (const k of Object.keys(VIEWS)) $('v-' + k).hidden = k !== v;
  const age = sy && sy.at ? (Date.now() - Date.parse(sy.at)) / DAY : null, rm = $('remind');
  rm.hidden = !(age != null && age >= 2 && v !== 'importer');
  if (!rm.hidden) rm.innerHTML = `<b>Ta dernière synchro date de ${plural(Math.floor(age), 'jour')}.</b> Endstep efface les replays au bout de quelques jours : ouvre endstep (l’extension synchronise toute seule) pour ne perdre aucune partie.`;
  for (const a of $('nav').children) a.toggleAttribute('aria-current', a.getAttribute('href') === '#' + v);
  const nv = $('nav'), cur = nv.querySelector('[aria-current]');
  if (cur && (cur.offsetLeft < nv.scrollLeft || cur.offsetLeft + cur.offsetWidth > nv.scrollLeft + nv.clientWidth)) nv.scrollLeft = cur.offsetLeft - 24;
  $('filters').hidden = v === 'importer';
  $('p-deck').hidden = v === 'cartes' || v === 'adversaires' || v === 'deck'; // stats du groupe : tous les decks
  if ($('dlg').open && S.view && S.view !== v) $('dlg').close();
  if (S.view === 'deck' && v !== 'deck') S.fresh = false;
  S.view = v; hidePv();
  for (const r of S.ros) r.disconnect(); S.ros = [];
  if (v === 'importer') { vImport(); $('bm').setAttribute('href', bmUrl()); if (document.activeElement === document.body || !document.activeElement) $('paste').focus({ preventScroll: true }); return; }
  fillFilters();
  const el = $('v-' + v);
  const y = window.scrollY;
  el.innerHTML = VIEWS[v]();
  window.scrollTo(0, y);
}
window.addEventListener('hashchange', () => { window.scrollTo(0, 0); renderNow(); });

/* ---------- événements ---------- */
for (const [id, k] of [['f-deck', 'deck'], ['f-period', 'period'], ['f-mode', 'mode'], ['f-fmt', 'fmt']]) $(id).addEventListener('change', e => { S.f[k] = e.target.value; saveF(); render(); });
$('f-bots').addEventListener('change', e => { S.f.bots = e.target.checked; saveF(); render(); });
document.addEventListener('click', async e => {
  const cp = e.target.closest('[data-cardpop]');
  if (cp && !cp.closest('#dlg')) { e.preventDefault(); openCard(cp.dataset.cardpop); return; }
  const cr = e.target.closest('#r-table tr[data-cmd]');
  if (cr) { openDeck(cr.dataset.cmd); return; }
  if (e.target.closest('#f-reset')) { Object.assign(S.f, { deck: '', period: 'all', mode: 'all', fmt: fmtDefault(), bots: false }); saveF(); render(); return; }
  const th = e.target.closest('#c-table th[data-k]');
  if (th) { const k = th.dataset.k; S.cs = { k, d: S.cs.k === k ? -S.cs.d : (k === 'name' ? 1 : -1) }; render(); return; }
  const kth = e.target.closest('#k-table th[data-k]');
  if (kth) { const k = kth.dataset.k, sk = 'ks'; S[sk] = { k, d: S[sk].k === k ? -S[sk].d : (k === 'name' || k === 'tavg' || k === 'tdv' ? 1 : -1) }; render(); return; }
  const kv = e.target.closest('[data-kview]');
  if (kv) { S.kView = kv.dataset.kview === 'hand' ? 'hand' : 'play'; S.openCard = ''; S.kAll = false; try { localStorage.setItem('estk-kv', S.kView); } catch { } render(); return; }
  const kr = e.target.closest('#k-table tr.pick');
  if (kr) { const n = kr.dataset.card; S.openCard = S.openCard === n ? '' : n; render(); return; }
  if (e.target.id === 'k-all') { S.kAll = true; render(); return; }
  const gs = e.target.closest('[data-goside]');
  if (gs) { S.side = gs.dataset.goside; S.kMin = 1; S.openCard = ''; location.hash = 'cartes'; return; }
  const hb = e.target.closest('[data-hide]');
  if (hb) {
    if (!S.db) return;
    const k = hb.dataset.hide; const ids = new Set(hidden); ids.has(k) ? ids.delete(k) : ids.add(k);
    hb.disabled = true;
    try { await write(col('meta').doc('hidden'), { ids: [...ids] }); toast(ids.has(k) ? 'Match masqué des statistiques' : 'Match réaffiché'); } catch { toast('Échec, réessaie'); hb.disabled = false; }
    return;
  }
  const kb = e.target.closest('[data-keep],[data-unkeep]');
  if (kb) {
    if (!S.db) return;
    const k = kb.dataset.keep || kb.dataset.unkeep; const keep = new Set(KEEP); kb.dataset.keep ? keep.add(k) : keep.delete(k);
    kb.disabled = true;
    try { await savePrefs({ keep: [...keep] }); toast(kb.dataset.keep ? 'Match compté dans les stats' : 'Match retiré des stats'); } catch { toast('Échec, réessaie'); kb.disabled = false; }
    return;
  }
  if (e.target.closest('[data-showhid]')) { S.showHidden = true; S.setOpen = true; }
  if (e.target.closest('#h-set > summary')) S.setOpen = !$('h-set').open;
  if (e.target.id === 'h-more') { S.histN += 60; render(); }
  if (e.target.id === 'd-go') { const t = $('d-txt'); S.dList = t ? t.value : ''; try { localStorage.setItem('estk-dlist', S.dList); } catch { } render(); return; }
  if (e.target.id === 'bm') { e.preventDefault(); toast('Glisse ce bouton dans ta barre de favoris (ne clique pas dessus ici).'); }
  if (e.target.id === 'bm-copy') { const u = bmUrl(); try { await navigator.clipboard.writeText(u); toast('Code du favori copié'); } catch { const t = $('bm-code'); t.hidden = false; t.value = u; t.focus(); t.select(); toast('Copie automatique refusée : le code est sélectionné, fais Ctrl+C.'); } }
  { const dc = e.target.closest('[data-deck]'); if (dc && dc.classList.contains('dchip')) { S.f.deck = dc.dataset.deck; saveF(); if ($('f-deck')) $('f-deck').value = S.f.deck; render(); return; } }
  if (e.target.id === 'x-games') csvGames();
  if (e.target.id === 'x-cards') csvCards();
  if (e.target.id === 'x-opp') csvOpp();
  if (e.target.id === 'x-backup') backupAll();
});
document.addEventListener('input', e => {
  if (e.target.id === 'd-txt') { S.dList = e.target.value; try { localStorage.setItem('estk-dlist', S.dList); } catch { } }
  if (e.target.id === 'k-q') { S.kQ = e.target.value; clearTimeout(S.qt); S.qt = setTimeout(() => { render(); requestAnimationFrame(() => { const i = $('k-q'); if (i) { i.focus(); i.setSelectionRange(i.value.length, i.value.length); } }); }, 250); }
  if (e.target.id === 'c-q') { S.cardQ = e.target.value; clearTimeout(S.qt); S.qt = setTimeout(() => { render(); requestAnimationFrame(() => { const i = $('c-q'); if (i) { i.focus(); i.setSelectionRange(i.value.length, i.value.length); } }); }, 250); }
});
document.addEventListener('change', e => {
  if (e.target.id === 'c-min') { S.cardMin = Number(e.target.value); render(); }
  if (e.target.id === 'k-side') { S.side = e.target.value; S.openCard = ''; render(); }
  if (e.target.id === 'k-type') { S.kType = e.target.value; render(); }
  if (e.target.id === 'k-col') { S.kCol = e.target.value; render(); }
  if (e.target.id === 'k-min') { S.kMin = Number(e.target.value); render(); }
  if (e.target.id === 'c-lands') { S.noLands = e.target.checked; render(); }
  if (e.target.id === 'o-danger') { S.oppDanger = e.target.checked; render(); }
  if (e.target.id === 'h-hid') { S.showHidden = e.target.checked; render(); }
  if (e.target.id === 'h-quick' && S.db) { const q = parseInt(e.target.value, 10) || 0; S.setOpen = true; savePrefs({ quick: q }).then(() => toast(q ? `Abandons avant le tour ${q + 1} retirés des stats` : 'Abandons rapides de nouveau comptés'), () => toast('Échec, réessaie')); }
  if (e.target.id === 'h-p') { S.histP = e.target.value; S.histN = 60; render(); }
  if (e.target.id === 'd-src') { S.dSrc = e.target.value; try { localStorage.setItem('estk-dsrc', S.dSrc); } catch { } render(); }
  if (e.target.dataset && e.target.dataset.igdeck != null && S.db) {
    const ign = new Set(IGN); e.target.checked ? ign.add(e.target.dataset.igdeck) : ign.delete(e.target.dataset.igdeck);
    S.setOpen = true;
    savePrefs({ ignoreDecks: [...ign] }).then(() => toast(e.target.checked ? 'Deck ignoré dans les stats' : 'Deck de nouveau compté'), () => toast('Échec, réessaie'));
  }
});
// clavier : Entrée ou Espace ouvre une fiche carte ou trie une colonne
document.addEventListener('keydown', e => {
  if ((e.key === 'Enter' || e.key === ' ') && e.target.matches && e.target.matches('#k-table tr.pick, #k-table th[data-k], #c-table th[data-k], [data-cardpop]:not(button), #r-table tr[data-cmd]')) { e.preventDefault(); e.target.click(); }
});
// fiches des decks adverses : construites à l'ouverture, et gardées ouvertes d'un rendu à l'autre
document.addEventListener('toggle', e => {
  const d = e.target; if (!d.matches || !d.matches('details.od')) return;
  const k = d.dataset.od;
  if (d.open && !S.openDecks.has(k)) { S.openDecks.add(k); render(); }
  else if (!d.open && S.openDecks.has(k)) S.openDecks.delete(k);
}, true);
document.addEventListener('paste', e => {
  const t = e.clipboardData && e.clipboardData.getData('text/plain');
  const fl = e.clipboardData && e.clipboardData.files;
  if (t && t.startsWith('ESTRACKER1:')) { e.preventDefault(); if (location.hash !== '#importer') location.hash = 'importer'; onText(t); }
  else if (fl && fl.length) { e.preventDefault(); onFiles(fl); }
  else if (e.target.id === 'paste') { e.preventDefault(); onText(t); }
});
const pz = $('paste');
pz.addEventListener('dragover', e => { e.preventDefault(); pz.classList.add('over'); });
pz.addEventListener('dragleave', () => pz.classList.remove('over'));
pz.addEventListener('drop', e => { e.preventDefault(); pz.classList.remove('over'); if (e.dataTransfer.files.length) onFiles(e.dataTransfer.files); });
$('file').addEventListener('change', e => { if (e.target.files.length) onFiles(e.target.files); e.target.value = ''; });
$('bm').setAttribute('href', bmUrl());
// la fiche d'une carte : se ferme par la croix, Échap ou un clic à côté
$('dlg').addEventListener('click', e => { if (e.target === $('dlg') || e.target.closest('#dlg-x')) $('dlg').close(); });
// recherche d'une carte : un nom choisi dans la liste ouvre sa fiche
// liste de suggestions avec image, type et résultats ; flèches + Entrée, ou clic ; « / » place le curseur dans la recherche
qc = $('q-card');
const ql = $('q-list'), gs = $('gs');
let qi = -1, qr = [];
const qStats = () => { if (QS) return QS; QS = new Map(); const Gf = RF(); if (Gf.length) { const R = cmdRatings(Gf); for (const r of cardStats(Gf, 'all', R)) QS.set(r.name, r); } return QS; };
const qFind = v => {
  const q = normName(v); if (!q) return [];
  const st = qStats(), a = [], b = [], by = (x, y) => ((st.get(y) || {}).n || 0) - ((st.get(x) || {}).n || 0) || x.localeCompare(y);
  for (const n of QN) { const k = normName(n); if (k.startsWith(q) || k.includes(' ' + q)) a.push(n); else if (k.includes(q)) b.push(n); }
  return [...a.sort(by), ...b.sort(by)].slice(0, 8);
};
const qMark = (n, v) => { const k = normName(n), q = normName(v), i = k.indexOf(q); return i < 0 || n.length !== k.length ? esc(n) : esc(n.slice(0, i)) + '<mark>' + esc(n.slice(i, i + q.length)) + '</mark>' + esc(n.slice(i + q.length)); };
const qSel = () => { ql.querySelectorAll('[role=option]').forEach((li, i) => li.setAttribute('aria-selected', i === qi)); qc.setAttribute('aria-activedescendant', qi >= 0 ? 'qo' + qi : ''); const li = $('qo' + qi); if (li) li.scrollIntoView({ block: 'nearest' }); };
qShow = () => {
  qr = qFind(qc.value); qi = qr.length ? 0 : -1;
  const st = qStats();
  ql.innerHTML = qr.length ? qr.map((n, i) => { const r = st.get(n), ty = typeFr((CINFO.get(n) || [])[2]); return `<li role="option" id="qo${i}" data-n="${esc(n)}" aria-selected="${i === qi}">${thumb(n)}<span><span class="cn">${qMark(n, qc.value)} ${costPips(n)}</span><small>${[ty, r && r.n ? `jouée dans ${plural(r.pg.size, 'partie')}${r.nd ? `, son joueur gagne ${pc(r.wr)}` : ''}` : 'pas encore jouée'].filter(Boolean).join(' · ')}</small></span></li>`; }).join('')
    : qc.value.trim() ? '<li class="none">Aucune carte de ce nom dans les parties importées.</li>' : '';
  ql.hidden = !ql.innerHTML; qc.setAttribute('aria-expanded', String(!ql.hidden)); qSel();
};
const qClose = () => { ql.hidden = true; qc.setAttribute('aria-expanded', 'false'); };
const qPick = n => { qc.value = ''; qClose(); gs.classList.remove('open'); qc.blur(); openCard(n); };
qc.addEventListener('input', qShow);
qc.addEventListener('focus', () => { if (qc.value) qShow(); });
qc.addEventListener('keydown', e => {
  if ((e.key === 'ArrowDown' || e.key === 'ArrowUp') && qr.length) { e.preventDefault(); if (ql.hidden) qShow(); qi = (qi + (e.key === 'ArrowDown' ? 1 : -1) + qr.length) % qr.length; qSel(); }
  else if (e.key === 'Enter') { e.preventDefault(); const n = qi >= 0 && !ql.hidden ? qr[qi] : findCard(qc.value); if (n) qPick(n); else if (qc.value.trim()) toast('Aucune carte ne correspond.'); }
  else if (e.key === 'Escape') { if (!ql.hidden) { e.preventDefault(); qClose(); } else { qc.value = ''; gs.classList.remove('open'); qc.blur(); } }
});
ql.addEventListener('mousedown', e => { e.preventDefault(); const li = e.target.closest('[data-n]'); if (li) qPick(li.dataset.n); });
qc.addEventListener('blur', () => setTimeout(() => { if (document.activeElement === qc) return; qClose(); if (!qc.value) gs.classList.remove('open'); }, 150));
$('gs-btn').addEventListener('click', () => { gs.classList.add('open'); qc.focus(); });
document.addEventListener('keydown', e => { if (e.key === '/' && !e.ctrlKey && !e.metaKey && !e.target.closest('input,textarea,select,[contenteditable]') && !$('dlg').open) { e.preventDefault(); gs.classList.add('open'); qc.focus(); } });
// hauteur de la barre d'onglets : les filtres se collent juste dessous
const setNavH = () => document.documentElement.style.setProperty('--navh', $('tabs').offsetHeight + 'px');
setNavH(); addEventListener('resize', setNavH);

/* ---------- données ---------- */
document.addEventListener('site-refresh', () => render());
rebuild(); render();
const snapMap = s => new Map(s.docs.map(d => [d.id, d.data()]));
const snapObj = s => Object.fromEntries(s.docs.map(d => [d.id, d.data()]));
// les parties d'un ami, relues quand il se resynchronise
async function fetchPlayer(id) {
  const b = 'p/' + id + '/';
  try {
    const [mb, rp, meta] = await Promise.all(['mb', 'rp', 'meta'].map(n => S.db.collection(b + n).get()));
    const o = { mb: snapMap(mb), rp: snapMap(rp), meta: snapObj(meta) };
    o.set = buildSet(o.mb, o.rp, o.meta);
    if (!S.reg.has(id)) return;
    S.others.set(id, o); rebuild(); render();
  } catch (e) { }
}
(async () => {
  const st = $('status');
  st.textContent = 'Connexion à tes données…';
  S.db = window.claude ? await window.claude.use('db') : null;
  if (!S.db) { st.textContent = 'Tes données ne sont pas accessibles ici : recharge la page.'; return; }
  // qui regarde : le propriétaire du tracker garde ses parties à la racine, chaque ami sous p/<son id>/
  const user = await window.claude.use('user');
  if (user) {
    try { S.uid = await user.id(); } catch { }
    try { S.owner = (await user.isOwner()) !== false; } catch { }
    try { S.canEdit = await user.canEdit(); } catch { }
  }
  if (!S.uid) S.owner = true;
  S.pfx = S.owner ? '' : 'p/' + S.uid + '/';
  if (S.owner && $('bk-box')) $('bk-box').hidden = false;
  const timer = setTimeout(() => { st.hidden = false; st.textContent = 'Tes données mettent du temps à arriver…'; }, 10000);
  const done = (k, snap) => { if (!snap.metadata.fromCache) S.got.add(k); if (S.got.size >= 3) { clearTimeout(timer); st.hidden = true; } };
  const fail = () => { clearTimeout(timer); st.hidden = false; st.textContent = 'La connexion à tes données a été perdue. Recharge la page.'; };
  col('mb').onSnapshot(s => { S.mb = snapMap(s); done('mb', s); rebuild(); render(); }, fail);
  col('rp').onSnapshot(s => { S.rp = snapMap(s); done('rp', s); rebuild(); render(); }, fail);
  col('meta').onSnapshot(s => { S.meta = snapObj(s); done('meta', s); rebuild(); render(); }, fail);
  if (!S.owner) {
    // pour un ami : les parties du propriétaire du tracker, à la racine
    const o = { mb: new Map(), rp: new Map(), meta: {}, set: null };
    S.others.set('', o);
    const up = () => { o.set = buildSet(o.mb, o.rp, o.meta); rebuild(); render(); };
    S.db.collection('mb').onSnapshot(s => { o.mb = snapMap(s); up(); }, () => { });
    S.db.collection('rp').onSnapshot(s => { o.rp = snapMap(s); up(); }, () => { });
    S.db.collection('meta').onSnapshot(s => { o.meta = snapObj(s); up(); }, () => { });
  }
  // les amis inscrits : chacun a sa fiche p/<son id> ; on relit ses parties quand sa date de synchro change
  S.db.collection('p').onSnapshot(s => {
    const ids = new Set();
    for (const d of s.docs) {
      if (d.id === S.uid) continue;
      const v = d.data() || {}, prev = S.reg.get(d.id);
      ids.add(d.id); S.reg.set(d.id, v);
      if (!prev || prev.at !== v.at) fetchPlayer(d.id);
    }
    for (const id of [...S.reg.keys()]) if (!ids.has(id)) { S.reg.delete(id); S.others.delete(id); }
    rebuild(); render();
  }, () => { });
})();
}
