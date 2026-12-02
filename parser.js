/* Lecture des replays endstep (.esreplay : JSONL compressé gzip).
   Ligne 1 : en-tête {format:"endstep-replay", seat, players, result, recordedAt, games, formatId}.
   Lignes suivantes : {t, k, at?} avec k = key (état complet), diff (patch), event (journal),
   action (mes actions), chapter (début/fin de manche), gap.
   Schéma de l'état lu dans le client endstep : players[i] (id = "i", name, life, poisonCounters,
   librarySize, handSize, hasConceded, hasLostGame, commanderTax, commanderDamage, hand, battlefield,
   graveyard, exile, commandZone), turnNumber, activePlayerId ("i"), status, winnerId ("i"), matchScore.
   Vérifié sur de vrais replays (29/11/2026) : les événements arrivent AVANT le diff d'état qui les reflète ;
   MULLIGAN est émis deux fois par mulligan ; HAND_SETTLED {amount, mulligans} donne la main finale ;
   GAME_OUTCOME {playerIndex = vainqueur, endReason: concede|normal} ; GAME_STARTED {playerIndex = joueur qui commence} ;
   PLAYER_DAMAGED {playerIndex = joueur blessé} ; les cartes ont isCommander ; status 'COMPLETE' seulement en fin de match ;
   des enregistrements {k:'rejected', action:n} annulent la n-ième action.
   Lecture 6 (29/11/2026) : pour les deux joueurs, capacités activées (k) et dégâts infligés à l'autre joueur (x) par carte ;
   cartes adverses vues sans être jouées (v = tour, s = b champ de bataille, g cimetière, x exil, r révélée, a capacité activée) ;
   main adverse (o, d) seulement si le replay en donne les noms. Les cartes d'un joueur contrôlées par l'autre restent à leur propriétaire.
   Lecture 7 (29/11/2026, vérifié sur un vrai replay) : la main adverse n'arrive que sous forme de cartes « Hidden card »
   (sans nom, coût ni type) : elles sont ignorées partout. Les cartes adverses n'ont pas le champ isCommander : les commandants
   adverses sont toutes les cartes de sa zone de commandement en début de manche (les deux partenaires compris).
   Lecture 8 (30/11/2026) : les cartes double face portent alternateFaceName (et isBackFace / isTransformed) ; chaque partie
   garde alt = {face arrière: face avant}, pour réunir les deux faces d'une même carte (ex. Sundering Eruption / Volcanic Fissure). */
(function (root) {
  'use strict';

  function applyPatch(cur, p) {
    if (!p || typeof p !== 'object') return cur;
    if ('s' in p) return p.s;
    if ('o' in p) {
      const base = cur && typeof cur === 'object' && !Array.isArray(cur) ? Object.assign({}, cur) : {};
      for (const k of Object.keys(p.o)) base[k] = applyPatch(base[k], p.o[k]);
      if (Array.isArray(p.d)) for (const k of p.d) delete base[k];
      return base;
    }
    if (Array.isArray(p.a)) {
      const byId = new Map();
      if (Array.isArray(cur)) for (const e of cur) if (e && typeof e === 'object' && (typeof e.id === 'string' || typeof e.id === 'number')) byId.set(e.id, e);
      return p.a.map(e => ('v' in e) ? e.v : (e.p ? applyPatch(byId.get(e.id), e.p) : byId.get(e.id)));
    }
    return cur;
  }

  async function gunzip(u8) {
    if (!(u8 && u8[0] === 31 && u8[1] === 139)) throw new Error("ce n'est pas un fichier replay endstep");
    const stream = new Blob([u8]).stream().pipeThrough(new DecompressionStream('gzip'));
    return await new Response(stream).text();
  }

  // endstep remplace les cartes qu'un joueur ne voit pas (main adverse, cartes face cachée) par « Hidden card »
  const HIDDEN = /^(hidden|face[- ]?down|unknown) card$/i;
  const hiddenName = n => typeof n === 'string' && HIDDEN.test(n.trim());
  const isCard = o => o && typeof o === 'object' && typeof o.name === 'string' && o.name !== '' && !hiddenName(o.name) && (typeof o.id === 'number' || typeof o.id === 'string');
  const typesOf = c => { const t = c.types ?? c.typeLine ?? c.type ?? c.cardTypes; return Array.isArray(t) ? t.join(' ') : (typeof t === 'string' ? t : ''); };
  const isLand = c => /\bland\b/i.test(typesOf(c));
  const isToken = c => c.isToken === true || c.token === true || /\btoken\b/i.test(typesOf(c)) || /\btoken$/i.test(c.name);
  // coût de mana ("{1}{U}{U}") et couleur ("U", "BG", "C" = incolore) tels que les donne le client endstep
  const costOf = c => { const v = c.manaCost ?? c.cost; return v == null ? null : String(v).slice(0, 40); };
  const colorOf = c => { const v = c.color ?? c.colors ?? c.colorIdentity; return Array.isArray(v) ? v.join('').slice(0, 6) : (v == null ? null : String(v).slice(0, 6)); };
  const cards = (p, z) => (p && Array.isArray(p[z])) ? p[z].filter(isCard) : [];
  const num = v => { const n = Number(v); return Number.isFinite(n) ? n : null; };
  const pidx = (state, ref) => {
    if (ref == null) return null;
    const ps = Array.isArray(state && state.players) ? state.players : [];
    for (let i = 0; i < ps.length; i++) if (ps[i] && ps[i].id != null && String(ps[i].id) === String(ref)) return i;
    const n = Number(ref);
    return Number.isInteger(n) && n >= 0 && n < ps.length ? n : null;
  };
  const deepMax = (v, d = 0) => {
    if (typeof v === 'number') return v;
    if (!v || typeof v !== 'object' || d > 4) return 0;
    let m = 0; for (const x of Object.values(v)) m = Math.max(m, deepMax(x, d + 1)); return m;
  };
  const cut = (v, n = 140) => { const s = typeof v === 'string' ? v : JSON.stringify(v); return s && s.length > n ? s.slice(0, n) + '…' : s; };

  const isMyCmd = (g, n) => g.myCmdSet ? g.myCmdSet.has(n) : n === g.myCmd;

  function newGame(n) {
    return {
      n, ready: true, chapter: false, outcome: null, winner: undefined, score: null, prevScore: null,
      t0: null, t1: null, turns: 0, first: null, open: null, openLands: null, openCmc: null,
      hand: new Set(), my: new Map(), opp: new Map(), info: new Map(), idName: new Map(),
      myCmd: '', oppCmd: '', mulls: [0, 0], myMullActs: 0, iConceded: false,
      land: [], oppLand: [], cast: [], oppCast: [], cmdCasts: [], oppCmdCasts: [],
      lifeMe: [], lifeOpp: [], final: null, myEvents: 0, oppEvents: 0, plays: new Set(),
      myBf: new Map(), oppSeen: new Map(), dmg: new Map(), endMsg: '', coin: '', lastTurnSeen: 0,
      settled: null, mullA: [0, 0], mullB: [0, 0], mullS: [null, null], outWinner: undefined, endReason: '', outSeen: false,
      lifeEv: [null, null], lastP: null, lastFrozen: false, myCmdSet: null, oppCmdSet: null, snapHow: '',
      myK: new Map(), oppK: new Map(), myX: new Map(), oppX: new Map(), oppSrc: new Map(),
      oppOpen: null, oppSettled: null, oppHand: new Set(), oppHandMax: 0, oppHidden: 0, cmdHow: ['', ''], oppZone: null,
      alt: new Map()
    };
  }

  function parseText(txt, meta) {
    meta = meta || {};
    const lines = txt.split(/\r?\n/);
    let head;
    try { head = JSON.parse(lines[0]); } catch (e) { throw new Error("en-tête illisible"); }
    if (!head || head.format !== 'endstep-replay') throw new Error("ce n'est pas un fichier replay endstep");
    const hp = Array.isArray(head.players) ? head.players : [];
    const meH = hp.find(p => p.seat === head.seat) || {};
    const oppH = hp.find(p => p.seat !== head.seat) || {};
    const myName = meH.name || '';
    let state = null, cur = null, lastTurn = 0;
    const out = [];
    const probe = { kinds: {}, events: {}, actions: {}, samples: {}, header: { seat: head.seat, players: hp.length, formatId: head.formatId, result: head.result, games: head.games, formatVersion: head.formatVersion } };

    // Format récent : l'événement HAND_SETTLED donne la taille finale de la main et le nombre de mulligans.
    const hasSettle = txt.indexOf('"HAND_SETTLED"') >= 0;
    const start = n => { cur = newGame(n); out.push(cur); };
    const mullOf = (g, i) => g.mullS[i] != null ? g.mullS[i] : Math.max(g.mullA[i] || 0, g.mullB[i] || 0);
    // commandant(s) : cartes marquées isCommander ; sinon (cartes adverses, qui n'ont pas ce champ) toutes les cartes de la zone
    // de commandement, deux partenaires compris, sans les emblèmes, donjons ni compagnons
    const notCmd = x => isToken(x) || x.isCompanion === true || /\b(emblem|dungeon|plane|phenomenon|scheme|conspiracy|vanguard)\b/i.test(typesOf(x));
    const cmdNames = p => {
      const z = cards(p, 'commandZone');
      let c = z.filter(x => x.isCommander === true), how = 'flag';
      if (!c.length) { c = cards(p, 'battlefield').filter(x => x.isCommander === true); how = 'bf'; }
      if (!c.length) { c = z.filter(x => !notCmd(x)); how = 'zone'; }
      const n = [...new Set(c.map(x => x.name))].sort(); n.how = how; n.zone = z.map(x => x.name); return n;
    };
    const meIdx = () => {
      const ps = state && Array.isArray(state.players) ? state.players : [];
      let i = ps.findIndex(p => p && p.name === myName);
      if (i < 0 && Number.isInteger(head.seat) && head.seat < ps.length) i = head.seat;
      return i < 0 ? 0 : i;
    };
    const turnNow = () => num(state && state.turnNumber) || 0;
    const note = (name, c) => {
      if (!cur.info.has(name)) cur.info.set(name, [num(c.cmc ?? c.manaValue) ?? null, isLand(c) ? 1 : 0, typesOf(c).slice(0, 60), costOf(c), colorOf(c)]);
      // carte double face : endstep donne le nom de l'autre face ; on note « face arrière -> face avant »
      const af = c.alternateFaceName;
      if (typeof af === 'string' && af && af !== name && af.length <= 150 && !hiddenName(af) && !cur.alt.has(name) && !cur.alt.has(af)) {
        const back = c.isBackFace === true || c.isBackFace === 'true' || c.isTransformed === true || c.isTransformed === 'true';
        if (back) cur.alt.set(name, af); else cur.alt.set(af, name);
      }
    };
    const myCard = name => { let r = cur.my.get(name); if (!r) { r = {}; cur.my.set(name, r); } return r; };
    const oppCard = name => { let r = cur.opp.get(name); if (!r) { r = {}; cur.opp.set(name, r); } return r; };
    const tokName = n => /\btoken$/i.test(String(n || ''));
    const myHand = () => { const ps = (state && state.players) || []; return cards(ps[meIdx()], 'hand').filter(c => !isToken(c)); };
    const snapshotOpen = (how, hh) => {
      if (cur.open || !state) return;
      const h = hh || myHand();
      cur.snapHow = how || '';
      cur.open = h.map(c => c.name);
      cur.openLands = h.filter(isLand).length;
      const cm = h.filter(c => !isLand(c)).map(c => num(c.cmc ?? c.manaValue)).filter(v => v != null);
      cur.openCmc = cm.length ? Math.round(10 * cm.reduce((a, b) => a + b, 0) / cm.length) / 10 : null;
      for (const c of h) { cur.hand.add(String(c.id)); note(c.name, c); const r = myCard(c.name); r.o = 1; r.d = 0; }
    };
    // main de départ = première main qui a la taille annoncée par HAND_SETTLED (après les cartes remises sous la bibliothèque)
    const trySettled = () => { if (cur.open || cur.settled == null || !state) return; const h = myHand(); if (h.length === cur.settled) snapshotOpen('settled', h); };

    // Après un mulligan, les cartes partent sous la bibliothèque APRÈS la décision de garder :
    // on n'utilise « main gardée » que si la main a déjà sa taille finale.
    const keepDone = me => {
      const m = Math.max(mullOf(cur, meIdx()), cur.myMullActs || 0);
      if (!m) return true;
      const n = cards(me, 'hand').filter(c => !isToken(c)).length;
      return n > 0 && n <= 7 - m;
    };
    const scan = () => {
      if (!state) return;
      if (!cur) start(1);
      if (!cur.ready) {
        const t = turnNow();
        if (t > 0 && t <= 1 && lastTurn > 1) cur.ready = true; else return;
      }
      const ps = Array.isArray(state.players) ? state.players : [];
      const mi = meIdx(), oi = ps.length > 1 ? (mi === 0 ? 1 : 0) : null;
      const me = ps[mi], opp = oi == null ? null : ps[oi];
      const t = turnNow();
      if (t > cur.turns) {
        cur.turns = t;
        if (me && num(me.life) != null) cur.lifeMe[t] = num(me.life);
        if (opp && num(opp.life) != null) cur.lifeOpp[t] = num(opp.life);
      }
      if (cur.first == null && t === 1 && state.activePlayerId != null) cur.first = pidx(state, state.activePlayerId);
      if (!cur.myCmd) { const n = cmdNames(me); if (n.length) { cur.myCmd = n.join(' + '); cur.myCmdSet = new Set(n); cur.cmdHow[0] = n.how; for (const c of [...cards(me, 'commandZone'), ...cards(me, 'battlefield')]) if (cur.myCmdSet.has(c.name)) note(c.name, c); } }
      if (!cur.oppCmd) { const n = cmdNames(opp); if (n.length) { cur.oppCmd = n.join(' + '); cur.oppCmdSet = new Set(n); cur.cmdHow[1] = n.how; cur.oppZone = n.zone.slice(0, 6); for (const c of [...cards(opp, 'commandZone'), ...cards(opp, 'battlefield')]) if (cur.oppCmdSet.has(c.name)) note(c.name, c); } }
      if (!cur.open) {
        if (hasSettle) {
          if (cur.settled != null && t <= 1) trySettled();
          else if (t >= 2) snapshotOpen(cur.settled != null ? 'late' : 'nosettle');
        } else if (t >= 1 && (t >= 2 || cur.turnBegan || (cur.keptSeen && keepDone(me)))) snapshotOpen('legacy');
      }
      if (!cur.lastFrozen) {
        cur.lastP = ps.map(p => ({ life: num(p && p.life), poison: num(p && p.poisonCounters) || 0, conceded: !!(p && p.hasConceded), lost: !!(p && p.hasLostGame), lib: num(p && p.librarySize), cmd: deepMax(p && p.commanderDamage) }));
        if (cur.outSeen) cur.lastFrozen = true;
      }
      if (cur.open) {
        for (const c of cards(me, 'hand')) {
          if (isToken(c)) continue;
          cur.idName.set(String(c.id), c.name); note(c.name, c);
          const k = String(c.id);
          if (!cur.hand.has(k)) { cur.hand.add(k); const r = myCard(c.name); if (r.d == null) r.d = t; }
        }
        for (const z of ['battlefield', 'graveyard', 'exile']) {
          for (const c of cards(me, z)) { cur.idName.set(String(c.id), c.name); note(c.name, c); if (z === 'battlefield' && !isToken(c) && !cur.myBf.has(c.name)) cur.myBf.set(c.name, t); }
          for (const c of cards(opp, z)) {
            if (isToken(c) || (c.ownerId != null && opp.id != null && String(c.ownerId) !== String(opp.id))) continue;
            note(c.name, c);
            if (!cur.oppSeen.has(c.name)) { cur.oppSeen.set(c.name, t); cur.oppSrc.set(c.name, z === 'battlefield' ? 'b' : z === 'graveyard' ? 'g' : 'x'); }
          }
        }
      }
      // main adverse : utilisée seulement si le replay donne le nom des cartes (en pratique elles arrivent en « Hidden card »)
      if (opp) {
        if (Array.isArray(opp.hand)) { const hn = opp.hand.filter(c => c && hiddenName(c.name)).length; if (hn > cur.oppHidden) cur.oppHidden = hn; }
        const oh = cards(opp, 'hand').filter(c => !isToken(c));
        if (oh.length > cur.oppHandMax) cur.oppHandMax = oh.length;
        if (oh.length) {
          if (!cur.oppOpen && cur.oppSettled != null && t <= 1 && oh.length === cur.oppSettled) {
            cur.oppOpen = oh.map(c => c.name);
            for (const c of oh) { cur.oppHand.add(String(c.id)); note(c.name, c); const r = oppCard(c.name); r.o = 1; r.d = 0; }
          } else if (cur.oppOpen) {
            for (const c of oh) { const k = String(c.id); if (!cur.oppHand.has(k)) { cur.oppHand.add(k); note(c.name, c); const r = oppCard(c.name); if (r.d == null) r.d = t; } }
          }
        }
      }
      if (state.status === 'COMPLETE') {
        cur.winner = state.winnerId == null ? null : state.winnerId;
        cur.final = ps.map(p => ({ life: num(p && p.life), poison: num(p && p.poisonCounters) || 0, conceded: !!(p && p.hasConceded), lost: !!(p && p.hasLostGame), lib: num(p && p.librarySize), cmd: deepMax(p && p.commanderDamage) }));
      }
      const ms = state.matchScore;
      if (ms && typeof ms.player0Wins === 'number') cur.score = [ms.player0Wins, ms.player1Wins];
      lastTurn = t;
    };

    const onEvent = (e, at) => {
      if (!cur) start(1);
      const type = e.type;
      let pi = e.playerIndex != null ? num(e.playerIndex) : null;
      if (pi == null && e.playerName && state && Array.isArray(state.players)) { const k = state.players.findIndex(p => p && p.name === e.playerName); if (k >= 0) pi = k; }
      if (!cur.ready && (type === 'MULLIGAN' || type === 'HAND_KEPT' || type === 'HAND_SETTLED' || type === 'GAME_STARTED')) cur.ready = true;
      probe.events[type] = (probe.events[type] || 0) + 1;
      if (!probe.samples[type] || probe.samples[type].length < 2) {
        const s = {}; for (const k of Object.keys(e).slice(0, 24)) s[k] = cut(e[k], 90);
        (probe.samples[type] = probe.samples[type] || []).push(s);
      }
      const mi = meIdx(); const t = num(e.turnNumber) || turnNow();
      const mine = pi != null && pi === mi;
      switch (type) {
        // endstep envoie deux événements par mulligan : « X chose to mulligan » puis « X mulliganed to N » (avec amount)
        case 'MULLIGAN': if (pi != null && pi < 2) { if (e.amount != null) cur.mullA[pi]++; else cur.mullB[pi]++; } break;
        case 'HAND_KEPT': if (mine) cur.keptSeen = true; break;
        case 'HAND_SETTLED':
          if (pi != null && pi < 2) { const m = num(e.mulligans); if (m != null) cur.mullS[pi] = m; }
          if (mine) { const a = num(e.amount); if (a != null) cur.settled = a; trySettled(); }
          else if (pi != null && pi < 2) { const a = num(e.amount); if (a != null) cur.oppSettled = a; }
          break;
        case 'GAME_STARTED': if (cur.first == null && pi != null) cur.first = pi; break;
        case 'TURN_BEGAN':
          if (!cur.ready && (num(e.turnNumber) === 1)) cur.ready = true;
          cur.turnBegan = true;
          if (cur.first == null && (num(e.turnNumber) === 1 || turnNow() <= 1) && pi != null) cur.first = pi;
          if (!cur.open && cur.ready && !hasSettle) snapshotOpen('turn');
          break;
        case 'SPELL_CAST': case 'LAND_PLAYED': {
          const name = e.cardName; if (!name || pi == null) break;
          // un sort lancé face cachée compte comme sort lancé, mais pas comme carte
          const land = type === 'LAND_PLAYED', hid = hiddenName(name);
          if (mine) {
            cur.myEvents++;
            if (!hid) { const r = myCard(name); if (r.p == null) r.p = t; r.c = (r.c || 0) + 1; }
            if (land) cur.land.push(t); else { cur.cast.push(t); if (!hid && (cur.myCmdSet ? cur.myCmdSet.has(name) : name === cur.myCmd)) cur.cmdCasts.push(t); }
          } else {
            cur.oppEvents++;
            if (!hid) { const r = oppCard(name); if (r.p == null) r.p = t; r.c = (r.c || 0) + 1; }
            if (land) cur.oppLand.push(t); else { cur.oppCast.push(t); if (!hid && (cur.oppCmdSet ? cur.oppCmdSet.has(name) : name === cur.oppCmd)) cur.oppCmdCasts.push(t); }
          }
          break;
        }
        case 'PLAYER_DAMAGED': {
          const src0 = e.cardName || e.sourceCardName, src = hiddenName(src0) ? '' : src0; const amt = num(e.amount) || 0;
          // playerIndex = joueur qui subit les dégâts
          const toMe = pi != null ? pi === mi : !cur.my.has(src);
          if (src && amt > 0 && toMe) cur.dmg.set(src, (cur.dmg.get(src) || 0) + amt);
          // dégâts infligés par chaque carte à l'autre joueur (pas ceux d'un terrain à son propre joueur, ni ceux des jetons)
          if (src && amt > 0 && !tokName(src)) {
            const id = e.cardId != null ? String(e.cardId) : null;
            const fromMe = id != null ? cur.idName.has(id) : cur.my.has(src);
            if (toMe && !fromMe) cur.oppX.set(src, (cur.oppX.get(src) || 0) + amt);
            else if (!toMe && fromMe) cur.myX.set(src, (cur.myX.get(src) || 0) + amt);
          }
          break;
        }
        case 'ABILITY_ACTIVATED': {
          const name = e.cardName; if (!name || pi == null || tokName(name) || hiddenName(name)) break;
          const m = mine ? cur.myK : cur.oppK; m.set(name, (m.get(name) || 0) + 1);
          if (!mine && !cur.opp.has(name) && !cur.oppSeen.has(name)) { cur.oppSeen.set(name, t); cur.oppSrc.set(name, 'a'); }
          break;
        }
        case 'CARD_REVEALED': {
          // « Look at X's hand: … » : les cartes appartiennent à X (playerIndex peut désigner celui qui regarde)
          const ns = Array.isArray(e.cardNames) ? e.cardNames : (e.cardName ? [e.cardName] : []);
          const ids = Array.isArray(e.cardIds) ? e.cardIds.map(String) : (e.cardId != null ? [String(e.cardId)] : []);
          const mm = /(?:at|reveals?|revealed)\s+(.+?)'s\s+(?:hand|library|graveyard)/i.exec(String(e.message || ''));
          const who = (mm && mm[1]) || e.playerName;
          const ps = (state && Array.isArray(state.players)) ? state.players : [];
          const owner = who ? ps.findIndex(p => p && p.name === who) : -1;
          if (owner < 0 || owner === mi) break;
          ns.forEach((n, i) => {
            if (!n || typeof n !== 'string' || tokName(n) || hiddenName(n) || (ids[i] && cur.idName.has(ids[i]))) return;
            if (!cur.opp.has(n) && !cur.oppSeen.has(n)) { cur.oppSeen.set(n, t); cur.oppSrc.set(n, 'r'); }
          });
          break;
        }
        case 'PLAYER_LIFE_CHANGED': { const v = num(e.newValue); if (pi != null && pi < 2 && v != null) cur.lifeEv[pi] = v; break; }
        case 'GAME_OUTCOME':
          // playerIndex = vainqueur ; endReason = concede, normal…
          cur.outSeen = true;
          if (pi != null) cur.outWinner = pi; else if (/draw|nul|égalité/i.test(e.message || '')) cur.outWinner = null;
          if (e.endReason) cur.endReason = cut(String(e.endReason), 40);
          if (e.message) cur.endMsg = cut(e.message, 160);
          break;
        case 'GAME_FINISHED': if (e.message && !cur.endMsg) cur.endMsg = cut(e.message, 160); break;
        case 'COIN_FLIP': if (e.message) cur.coin = cut(e.message, 120); break;
      }
    };

    let actN = 0; const acts = [];
    const undo = x => {
      const a = x.a, g = x.g;
      if (a.type === 'PLAY_CARD' && a.cardId != null) g.plays.delete(String(a.cardId));
      else if (a.type === 'MULLIGAN') g.myMullActs = Math.max(0, g.myMullActs - 1);
      else if (a.type === 'CONCEDE' || a.type === 'CONCEDE_MATCH') g.iConceded = false;
    };
    for (let i = 1; i < lines.length; i++) {
      const line = lines[i]; if (!line) continue;
      let r; try { r = JSON.parse(line); } catch (e) { continue; }
      if (!r || typeof r !== 'object') continue;
      probe.kinds[r.k] = (probe.kinds[r.k] || 0) + 1;
      const at = num(r.at);
      if (r.k === 'chapter') {
        if (r.edge === 'start') {
          if (cur && !cur.chapter && cur.my.size === 0 && cur.opp.size === 0 && !cur.open) { cur.n = num(r.game) || cur.n; }
          else if (!cur || cur.chapter) { const prev = cur; start(num(r.game) || out.length + 1); cur.prevScore = prev ? prev.score : null; cur.ready = !prev; }
          else cur.n = num(r.game) || cur.n;
          cur.chapter = true;
        } else if (cur && r.edge === 'end') { if (r.outcome) cur.outcome = r.outcome; cur.ended = true; }
        continue;
      }
      if (cur && at != null && !cur.ended) { if (cur.t0 == null) cur.t0 = at; cur.t1 = at; } else if (!cur && at != null) { start(1); cur.t0 = at; cur.t1 = at; }
      if (r.k === 'key' && r.state) { state = r.state; if (cur && !cur.ready) cur.ready = true; scan(); }
      else if (r.k === 'diff' && r.patch) { state = applyPatch(state, r.patch); scan(); }
      else if (r.k === 'event' && r.event && typeof r.event.type === 'string') onEvent(r.event, at);
      else if (r.k === 'rejected') { const x = acts[num(r.action)]; if (x) undo(x); }
      else if (r.k === 'action' && r.action) {
        if (!cur) start(1);
        const a = r.action; probe.actions[a.type] = (probe.actions[a.type] || 0) + 1;
        acts[++actN] = { g: cur, a };
        if (a.type === 'PLAY_CARD' && a.cardId != null) cur.plays.add(String(a.cardId));
        else if (a.type === 'MULLIGAN') cur.myMullActs++;
        else if (a.type === 'KEEP_HAND') cur.keptSeen = true;
        else if (a.type === 'CONCEDE' || a.type === 'CONCEDE_MATCH') cur.iConceded = true;
      }
    }

    if (state) {
      const ps = Array.isArray(state.players) ? state.players : [];
      const p0 = ps[0] || {};
      probe.stateKeys = Object.keys(state).slice(0, 40);
      probe.playerKeys = Object.keys(p0).slice(0, 60);
      probe.zones = ps.map(p => { const o = {}; for (const k of Object.keys(p || {})) if (Array.isArray(p[k])) o[k] = p[k].length; return o; });
      probe.scalars = ps.map(p => { const o = {}; for (const k of Object.keys(p || {})) if (p[k] == null || typeof p[k] !== 'object') o[k] = cut(p[k], 30); return o; });
      const anyCard = ['hand', 'battlefield', 'graveyard', 'exile', 'commandZone'].map(z => cards(ps[meIdx()], z)[0]).find(Boolean);
      const oppP = ps[meIdx() === 0 ? 1 : 0], oc = oppP && Array.isArray(oppP.hand) ? oppP.hand[0] : null;
      if (oc && typeof oc === 'object') probe.oppHandCard = Object.keys(oc).slice(0, 30).join(',') + (typeof oc.name === 'string' && oc.name && !hiddenName(oc.name) ? ' (nom visible)' : ' (nom caché)');
      const ov = oppP ? ['commandZone', 'battlefield', 'graveyard'].map(z => cards(oppP, z)[0]).find(Boolean) : null;
      if (ov) probe.oppCardKeys = Object.keys(ov).slice(0, 40).join(',');
      if (anyCard) { const s = {}; for (const k of Object.keys(anyCard).slice(0, 40)) s[k] = cut(anyCard[k], 60); probe.card = s; }
    }

    const res = { win: 'W', loss: 'L', draw: 'D' };
    const games = out.filter(g => g.my.size || g.opp.size || g.open || g.turns).map(g => finish(g));
    function finish(g) {
      const mi = meIdx(), oi = mi === 0 ? 1 : 0;
      let result = '';
      if (g.outWinner !== undefined) result = g.outWinner === null ? 'D' : (g.outWinner === mi ? 'W' : 'L');
      if (!result && g.winner !== undefined) result = g.winner === null ? 'D' : (Number(g.winner) === mi ? 'W' : 'L');
      if (!result && g.score) { const p = g.prevScore || [0, 0]; const a = g.score[mi] - (p[mi] || 0), b = g.score[oi] - (p[oi] || 0); if (a > b) result = 'W'; else if (b > a) result = 'L'; }
      if (!result && res[g.outcome]) result = res[g.outcome];
      if (!result && g.iConceded) result = 'L';
      if (!result && out.length <= 1 && res[head.result]) result = res[head.result];
      // cartes jouées : journal en priorité, sinon actions PLAY_CARD, sinon apparition sur le champ de bataille
      if (!g.myEvents) {
        for (const id of g.plays) { const n = g.idName.get(id); if (n) { const r = g.my.get(n) || {}; if (r.p == null) r.p = g.turns || 0; r.c = (r.c || 0) + 1; g.my.set(n, r); } }
        if (!g.plays.size) for (const [n, t] of g.myBf) { if (isMyCmd(g, n)) continue; const r = g.my.get(n) || {}; if (r.p == null) { r.p = t; r.c = 1; } g.my.set(n, r); }
      }
      if (!g.oppEvents) { for (const [n, t] of g.oppSeen) if (!g.opp.has(n)) g.opp.set(n, { p: t, c: 1 }); }
      else for (const [n, t] of g.oppSeen) { const r = g.opp.get(n); if (!r) g.opp.set(n, { v: t, s: g.oppSrc.get(n) }); else if (r.p == null && r.v == null) { r.v = t; r.s = g.oppSrc.get(n); } }
      let end = '';
      const f = g.final || g.lastP;
      const er = String(g.endReason || '').toLowerCase();
      if (result === 'D') end = 'nul';
      else if (result) {
        const loser = result === 'W' ? oi : mi; const L = f && f[loser];
        const lifeL = g.lifeEv[loser] != null ? g.lifeEv[loser] : (L ? L.life : null);
        if (/conce|forfeit|resign/.test(er)) end = 'abandon';
        else if (/time|clock/.test(er)) end = 'temps';
        else if (L && L.conceded) end = 'abandon';
        else if (lifeL != null && lifeL <= 0) end = 'vie';
        else if (L && L.poison >= 10) end = 'poison';
        else if (L && L.cmd >= 21) end = 'commandant';
        else if (L && L.lib === 0) end = 'pioche';
        else if (result === 'L' && g.iConceded) end = 'abandon';
        else if (/conced|abandon/i.test(g.endMsg)) end = 'abandon';
        else end = 'autre';
      }
      const cardsOut = {};
      for (const [n, r] of g.my) { if (isMyCmd(g, n) && r.o !== 1 && r.d == null && r.p == null) continue; const o = {}; if (r.o) o.o = 1; if (r.d != null) o.d = r.d; if (r.p != null) o.p = r.p; if (r.c) o.c = r.c; if (g.myK.get(n)) o.k = g.myK.get(n); if (g.myX.get(n)) o.x = g.myX.get(n); cardsOut[n] = o; }
      const oppOut = {};
      for (const [n, r] of g.opp) { const o = {}; for (const k of ['p', 'c', 'v', 's', 'o', 'd']) if (r[k] != null) o[k] = r[k]; if (g.oppK.get(n)) o.k = g.oppK.get(n); if (g.oppX.get(n)) o.x = g.oppX.get(n); oppOut[n] = o; }
      const info = {}; for (const [n, v] of g.info) if (cardsOut[n] || isMyCmd(g, n) || oppOut[n] || (g.oppCmdSet && g.oppCmdSet.has(n))) info[n] = v;
      const dmg = {}; for (const [n, v] of [...g.dmg].sort((a, b) => b[1] - a[1]).slice(0, 12)) dmg[n] = v;
      const life = (arr) => { const o = []; for (let i = 1; i < arr.length; i++) o.push(arr[i] == null ? null : arr[i]); return o; };
      return {
        g: g.n, res: result, play: g.first == null ? '' : (g.first === mi ? 'play' : 'draw'), turns: g.turns || null,
        dur: g.t0 != null && g.t1 != null && g.t1 > g.t0 ? Math.round((g.t1 - g.t0) / 1000) : null,
        mull: g.mullS[mi] != null ? g.mullS[mi] : Math.max(mullOf(g, mi), g.myMullActs || 0), oppMull: mullOf(g, oi),
        open: g.open || null, openLands: g.openLands, openCmc: g.openCmc,
        myCmd: g.myCmd, oppCmd: g.oppCmd, cmdCasts: g.cmdCasts, oppCmdCasts: g.oppCmdCasts,
        land: g.land, oppLand: g.oppLand, cast: g.cast, oppCast: g.oppCast,
        lifeMe: life(g.lifeMe), lifeOpp: life(g.lifeOpp),
        end, endMsg: g.endMsg, coin: g.coin,
        finalLife: (f || g.lifeEv[mi] != null || g.lifeEv[oi] != null) ? [g.lifeEv[mi] ?? (f && f[mi] ? f[mi].life : null), g.lifeEv[oi] ?? (f && f[oi] ? f[oi].life : null)] : null,
        endReason: g.endReason || undefined,
        cards: cardsOut, oppCards: oppOut, info, dmg, alt: g.alt.size ? Object.fromEntries(g.alt) : undefined,
        oppOpen: g.oppOpen || undefined
      };
    }
    probe.extracted = games.map(g => ({ g: g.g, res: g.res, play: g.play, turns: g.turns, mine: Object.keys(g.cards).length, opp: Object.keys(g.oppCards).length, oppSeen: Object.values(g.oppCards).filter(c => c.p == null).length, open: g.open ? g.open.length : null, mull: g.mull, myCmd: g.myCmd, oppCmd: g.oppCmd, end: g.end, er: g.endReason }));
    probe.hands = out.map(g => ({ g: g.n, settled: g.settled, how: g.snapHow, mullS: g.mullS, mullA: g.mullA, mullB: g.mullB, acts: g.myMullActs, oppNamed: g.oppHandMax, oppHidden: g.oppHidden, oppOpen: g.oppOpen ? g.oppOpen.length : null }));
    probe.cmd = out.map(g => ({ g: g.n, me: g.cmdHow[0], opp: g.cmdHow[1], oppZone: g.oppZone }));
    return {
      header: { me: myName, opp: oppH.name || '', oppBot: !!oppH.isBot, seat: head.seat, formatId: head.formatId || meta.formatId || null, result: head.result || null, recordedAt: head.recordedAt || meta.startedAt || null, games: head.games || games.length },
      games, probe
    };
  }

  async function parseBytes(u8, meta) { return parseText(await gunzip(u8), meta); }

  root.ESParser = { applyPatch, gunzip, parseText, parseBytes };
})(typeof window !== 'undefined' ? window : globalThis);
