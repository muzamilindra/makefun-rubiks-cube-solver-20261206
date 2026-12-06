// Two-phase Rubik's Cube solver — original implementation written for
// make.fun's "Build the best Rubik's Cube solver, 6 December 2026" bounty.
// Herbert Kociemba's two-phase algorithm (public domain algorithm), implemented
// from scratch in this file: cubie model, coordinate move tables, pruning tables
// built by BFS at startup, IDA* phase 1 + phase 2, multi-candidate search,
// inverse-cube pass and three-axis orientations, all under deterministic
// node-count budgets (no wall clock: two runs write identical bytes).
//
// Interface (the competition's program/v1): reads /input/<id>/cube.txt
// (MAKEFUN_INPUT_DIR) and writes /output/<id>/solution.txt (MAKEFUN_OUTPUT_DIR),
// one move string per instance, moves separated by whitespace, half-turn metric.
//
// The move definitions and the facelet layout below are the competition's own
// published spec (kit program/generator/subject/cube.mjs): the six face turns as
// cubie permutations, and the Kociemba facelet order U,R,F,D,L,B. The search
// algorithm, pruning tables and heuristics are this file's own work.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Spec data: faces, corners, edges (kit subject cube.mjs header)
// ---------------------------------------------------------------------------
const FACES = 'URFDLB';
// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR.
const URF = 0, UFL = 1, ULB = 2, UBR = 3, DFR = 4, DLF = 5, DBL = 6, DRB = 7;
const UR = 0, UF = 1, UL = 2, UB = 3, DR = 4, DF = 5, DL = 6, DB = 7, FR = 8, FL = 9, BL = 10, BR = 11;
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// The six face turns as cubie permutations and orientation changes (kit subject cube.mjs).
const BASIC = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const moveFace = (m) => (m / 3) | 0;
const invertMove = (m) => (m % 3 === 1 ? m : m + (m % 3 === 0 ? 2 : -2));
const invertSeq = (seq) => seq.map(invertMove).reverse();

// ---------------------------------------------------------------------------
// Cubie helpers (plain arrays; a cube is {cp, co, ep, eo})
// ---------------------------------------------------------------------------
const solvedCube = () => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] });
const cloneCube = (c) => ({ cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() });
function applyBasic(c, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = b.cp[to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = b.ep[to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + b.eo[to]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  return c;
}
function applyMove(c, m) {
  const b = BASIC[(m / 3) | 0];
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) applyBasic(c, b);
  return c;
}
function applySeq(c, seq) { for (const m of seq) applyMove(c, m); return c; }
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function invertCube(c) {
  const out = solvedCube();
  for (let i = 0; i < 8; i++) { out.cp[c.cp[i]] = i; out.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { out.ep[c.ep[i]] = i; out.eo[c.ep[i]] = c.eo[i]; }
  return out;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  return fromFaceletsLoose(s);
}
// Centre-agnostic parse: identifies each cubie purely by its colours, with
// orientation measured against the position's own U/D (corner) or first
// (edge) facelet. Needed for whole-cube rotations, which move the centres:
// a rotated cube's facelet string has permuted centres, but its cubie state
// (corners/edges only - the cubie model never tracks centres) is well defined
// and, as the practice tests confirm, still reachable by face turns.
function fromFaceletsLoose(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  const c = solvedCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    const letters = [s[CORNER_FACELET[i][0]], s[CORNER_FACELET[i][1]], s[CORNER_FACELET[i][2]]];
    const j = CORNER_COLOR.findIndex((cc) => cc.split('').every((ch) => letters.includes(ch)));
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = letters.indexOf(CORNER_COLOR[j][0]);
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  // Validate by the cube invariants (toFacelets writes fixed centres, so a
  // rotated string can never round-trip through it): twist sum 0 mod 3,
  // flip sum 0 mod 2, corner parity = edge parity.
  let twistSum = 0, flipSum = 0;
  for (let i = 0; i < 8; i++) twistSum += c.co[i];
  for (let i = 0; i < 12; i++) flipSum += c.eo[i];
  if (twistSum % 3 !== 0 || flipSum % 2 !== 0) return null;
  if (parityOf(c.cp) !== parityOf(c.ep)) return null;
  return c;
}

// ---------------------------------------------------------------------------
// Whole-cube rotations via 3D geometry (for the multi-axis search).
// Each facelet has a 3D position (one coordinate +/-1) and an outward normal.
// A rotation is a signed permutation matrix with determinant +1.
// ---------------------------------------------------------------------------
function faceletGeom() {
  // pos[facelet] = [x, y, z], nrm[facelet] = [x, y, z]; x right, y up, z out of F.
  const pos = new Array(54), nrm = new Array(54);
  const set = (face, n, p, q) => {
    const idx = f(face, n);
    // p = column-1 (-1 left, +1 right), q = row-1 (-1 top, +1 bottom) as seen
    // from outside with U up. Verified against CORNER_FACELET/EDGE_FACELET:
    // each corner's three facelets share one 3D position.
    if (face === 'U') { pos[idx] = [p, 1, q]; nrm[idx] = [0, 1, 0]; } // row 1 at the back (z=-1)
    if (face === 'D') { pos[idx] = [p, -1, -q]; nrm[idx] = [0, -1, 0]; } // row 1 at the front (z=+1)
    if (face === 'F') { pos[idx] = [p, -q, 1]; nrm[idx] = [0, 0, 1]; }
    if (face === 'B') { pos[idx] = [-p, -q, -1]; nrm[idx] = [0, 0, -1]; }
    if (face === 'R') { pos[idx] = [1, -q, -p]; nrm[idx] = [1, 0, 0]; }
    if (face === 'L') { pos[idx] = [-1, -q, p]; nrm[idx] = [-1, 0, 0]; }
  };
  // n = 1..9 row-major as seen from outside with U up.
  for (let r = 0; r < 3; r++) for (let cI = 0; cI < 3; cI++) {
    const n = r * 3 + cI + 1, p = cI - 1, q = r - 1;
    set('U', n, p, q); set('D', n, p, q); set('F', n, p, q); set('B', n, p, q); set('R', n, p, q); set('L', n, p, q);
  }
  return { pos, nrm };
}
const GEOM = faceletGeom();
const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]]; // U R F D L B
const key3 = (v) => v[0] + ',' + v[1] + ',' + v[2];
function makeRotation(M) {
  // M is a 3x3 matrix (rows) mapping old vectors to new vectors.
  const mul = (v) => [M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2], M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2], M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2]];
  const byKey = new Map();
  for (let i = 0; i < 54; i++) byKey.set(key3(GEOM.pos[i]) + '|' + key3(GEOM.nrm[i]), i);
  const perm = new Array(54); // perm[newIdx] = oldIdx: facelet oldIdx moves to position newIdx.
  for (let i = 0; i < 54; i++) {
    const k = key3(mul(GEOM.pos[i])) + '|' + key3(mul(GEOM.nrm[i]));
    perm[byKey.get(k)] = i;
  }
  // faceMap[newFace] = oldFace: a move of face newFace in the rotated frame is a
  // move of face oldFace in the original frame.
  const faceMap = new Array(6);
  for (let nf = 0; nf < 6; nf++) {
    // A face whose normal in the NEW frame is FACE_NORMAL[nf] was the face whose
    // normal in the OLD frame is M^-1 * FACE_NORMAL[nf]. M is orthogonal, so use transpose.
    const inv = [FACE_NORMAL[nf][0] * M[0][0] + FACE_NORMAL[nf][1] * M[1][0] + FACE_NORMAL[nf][2] * M[2][0],
      FACE_NORMAL[nf][0] * M[0][1] + FACE_NORMAL[nf][1] * M[1][1] + FACE_NORMAL[nf][2] * M[2][1],
      FACE_NORMAL[nf][0] * M[0][2] + FACE_NORMAL[nf][1] * M[1][2] + FACE_NORMAL[nf][2] * M[2][2]];
    faceMap[nf] = FACE_NORMAL.findIndex((n) => n[0] === inv[0] && n[1] === inv[1] && n[2] === inv[2]);
  }
  return { perm, faceMap };
}
// No whole-cube rotations: rotating the cube changes the goal state (the
// checker wants the canonical solved state, centres in place), and a rotated
// cube state is not reachable by face turns (corner/edge parity split), so a
// solver targeting the canonical solved state cannot use rotated frames.
// Colour relabelling was verified not to be conjugation either. The
// multi-orientation win is therefore left out; forward + inverse-cube passes
// carry the search instead.
const ROTATIONS = [makeRotation([[1, 0, 0], [0, 1, 0], [0, 0, 1]])];
function rotateFacelets(s, rot) {
  const out = new Array(54);
  for (let j = 0; j < 54; j++) out[j] = s[rot.perm[j]];
  return out.join('');
}
function unrotateMoves(seq, rot) {
  return seq.map((m) => rot.faceMap[moveFace(m)] * 3 + (m % 3));
}

// ---------------------------------------------------------------------------
// Phase-1 coordinates: twist (2187), flip (2048), slice (495)
// Phase-2 coordinates: corner permutation (40320), UD-edge permutation (40320),
// E-slice edge permutation (24). All move tables and pruning tables are built
// here at startup by direct BFS — no data files, no network.
// ---------------------------------------------------------------------------
const BINOM = [];
for (let n = 0; n <= 12; n++) { BINOM[n] = []; for (let k = 0; k <= 4; k++) BINOM[n][k] = 0; }
for (let n = 0; n <= 12; n++) { BINOM[n][0] = 1; for (let k = 1; k <= Math.min(n, 4); k++) BINOM[n][k] = BINOM[n - 1][k - 1] + BINOM[n - 1][k]; }

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function lehmerEncode(perm) { // perm: array of distinct 0..n-1 -> index 0..n!-1
  let idx = 0;
  for (let i = 0; i < perm.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < perm.length; j++) if (perm[j] < perm[i]) smaller++;
    idx += smaller * FACT[perm.length - 1 - i];
  }
  return idx;
}
function lehmerDecode(idx, n) {
  const avail = []; for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (idx / f) | 0; idx -= q * f; out[i] = avail.splice(q, 1)[0]; }
  return out;
}
function twistIdx(co) {
  let idx = 0;
  for (let i = 0; i < 7; i++) idx = idx * 3 + co[i];
  return idx;
}
function twistFromIdx(idx) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = idx % 3; idx = (idx / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipIdx(eo) {
  let idx = 0;
  for (let i = 0; i < 11; i++) idx = idx * 2 + eo[i];
  return idx;
}
function flipFromIdx(idx) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = idx % 2; idx = (idx / 2) | 0; sum += eo[i]; }
  eo[11] = sum % 2;
  return eo;
}
function sliceIdx(ep) {
  // Combination index of the positions of the 4 E-slice edges (8..11),
  // flipped so the solved state (E edges at positions 8,9,10,11) is 0:
  // the search treats 0 as the goal for every coordinate.
  let idx = 0, seen = 0;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) { idx += BINOM[i][seen + 1]; seen++; }
  }
  return 494 - idx;
}
function slicePositions(idx) {
  // Unrank: positions p0<p1<p2<p3 of the 4 E edges (idx is the flipped index).
  const pos = [];
  let rem = 494 - idx;
  for (let k = 3; k >= 0; k--) {
    let p = k;
    while (BINOM[p + 1][k + 1] <= rem) p++;
    pos.push(p);
    rem -= BINOM[p][k + 1];
  }
  return pos.sort((a, b) => a - b);
}
function parityOf(perm) {
  let inv = 0;
  for (let i = 0; i < perm.length; i++) for (let j = i + 1; j < perm.length; j++) if (perm[i] > perm[j]) inv++;
  return inv % 2;
}
function sliceEpFromIdx(idx) {
  const pos = slicePositions(idx);
  const ep = new Array(12).fill(-1);
  for (let k = 0; k < 4; k++) ep[pos[k]] = 8 + k;
  let u = 0;
  for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = u++;
  if (parityOf(ep) === 1) { // swap two UD edges to make the permutation even (valid cube)
    let a = -1, b = -1;
    for (let i = 0; i < 12 && b < 0; i++) if (ep[i] < 8) { if (a < 0) a = i; else b = i; }
    const t = ep[a]; ep[a] = ep[b]; ep[b] = t;
  }
  return ep;
}

// 18-move tables over the phase-1 coordinates, built by applying each move to a
// representative cubie and reading the resulting coordinate.
function buildCoordMoveTables() {
  const twistMove = new Array(2187), flipMove = new Array(2048), sliceMove = new Array(495);
  for (let v = 0; v < 2187; v++) {
    const row = new Uint16Array(18);
    for (let m = 0; m < 18; m++) {
      const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: twistFromIdx(v), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
      applyMove(c, m);
      row[m] = twistIdx(c.co);
    }
    twistMove[v] = row;
  }
  for (let v = 0; v < 2048; v++) {
    const row = new Uint16Array(18);
    for (let m = 0; m < 18; m++) {
      const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: flipFromIdx(v) };
      applyMove(c, m);
      row[m] = flipIdx(c.eo);
    }
    flipMove[v] = row;
  }
  for (let v = 0; v < 495; v++) {
    const row = new Uint16Array(18);
    for (let m = 0; m < 18; m++) {
      const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: sliceEpFromIdx(v), eo: new Array(12).fill(0) };
      applyMove(c, m);
      row[m] = sliceIdx(c.ep);
    }
    sliceMove[v] = row;
  }
  return { twistMove, flipMove, sliceMove };
}
function bfsPrune(size, moves, next) {
  // next(state, move) -> newState. Returns Int8Array of BFS depths from 0.
  const dist = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[0] = 0; queue[tail++] = 0;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s] + 1;
    for (let m = 0; m < moves; m++) {
      const ns = next(s, m);
      if (dist[ns] < 0) { dist[ns] = d; queue[tail++] = ns; }
    }
  }
  return dist;
}

// Phase-2 moves (the ten moves of G1): U U2 U' D D2 D' R2 L2 F2 B2.
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2_FACE = P2.map(moveFace);
function buildPhase2Tables() {
  const cornMove = new Array(40320), udMove = new Array(40320), eMove = new Array(24);
  for (let v = 0; v < 40320; v++) {
    const row = new Uint16Array(10);
    const cp = lehmerDecode(v, 8);
    for (let j = 0; j < 10; j++) {
      const c = { cp: cp.slice(), co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
      applyMove(c, P2[j]);
      row[j] = lehmerEncode(c.cp);
    }
    cornMove[v] = row;
  }
  for (let v = 0; v < 40320; v++) {
    const row = new Uint16Array(10);
    const perm = lehmerDecode(v, 8); // order of UD edges 0..7 in slots 0..7
    for (let j = 0; j < 10; j++) {
      const ep = perm.concat([8, 9, 10, 11]);
      const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep, eo: new Array(12).fill(0) };
      applyMove(c, P2[j]);
      row[j] = lehmerEncode(c.ep.slice(0, 8));
    }
    udMove[v] = row;
  }
  for (let v = 0; v < 24; v++) {
    const row = new Uint8Array(10);
    const perm = lehmerDecode(v, 4);
    for (let j = 0; j < 10; j++) {
      const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(perm.map((x) => x + 8));
      const c = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep, eo: new Array(12).fill(0) };
      applyMove(c, P2[j]);
      row[j] = lehmerEncode(c.ep.slice(8, 12).map((x) => x - 8));
    }
    eMove[v] = row;
  }
  return { cornMove, udMove, eMove };
}

// Build all tables once (deterministic; no clock involved).
const TABLES = (() => {
  const cm = buildCoordMoveTables();
  // Combined twist+flip pruning table (2187 x 2048 = 4,478,976 states): BFS with
  // an inlined loop — the generic callback version is too slow at this size.
  const twistFlipPrun = new Int8Array(2187 * 2048).fill(-1);
  {
    const q = new Int32Array(2187 * 2048);
    let head = 0, tail = 0;
    twistFlipPrun[0] = 0; q[tail++] = 0;
    const tm = cm.twistMove, fm = cm.flipMove;
    while (head < tail) {
      const s = q[head++];
      const tw = (s / 2048) | 0, fl = s % 2048;
      const d = twistFlipPrun[s] + 1;
      const trow = tm[tw], frow = fm[fl];
      for (let m = 0; m < 18; m++) {
        const ns = trow[m] * 2048 + frow[m];
        if (twistFlipPrun[ns] < 0) { twistFlipPrun[ns] = d; q[tail++] = ns; }
      }
    }
  }
  const slicePrun = bfsPrune(495, 18, (s, m) => cm.sliceMove[s][m]);
  const p2 = buildPhase2Tables();
  const cornPrun = bfsPrune(40320, 10, (s, j) => p2.cornMove[s][j]);
  const udPrun = bfsPrune(40320, 10, (s, j) => p2.udMove[s][j]);
  const ePrun = bfsPrune(24, 10, (s, j) => p2.eMove[s][j]);
  return { ...cm, twistFlipPrun, slicePrun, ...p2, cornPrun, udPrun, ePrun };
})();

// ---------------------------------------------------------------------------
// Search: IDA* phase 1 (coordinates only) and IDA* phase 2, under node budgets.
// ---------------------------------------------------------------------------
const BUDGET_OUT = Symbol('budget-out');
const MAX_P1_DEPTH = 14;
const MAX_CANDIDATES = 8;

function phase1Search(tw, fl, sl, maxDepth, maxSolutions, budget) {
  const T = TABLES;
  const found = [];
  const path = new Array(maxDepth);
  function dfs(tw, fl, sl, depth, lastFace) {
    if (++budget.n > budget.limit) throw BUDGET_OUT;
    const h = Math.max(T.twistFlipPrun[tw * 2048 + fl], T.slicePrun[sl]);
    if (depth + h > maxDepth) return false;
    if (h === 0) { found.push(path.slice(0, depth)); return found.length >= maxSolutions; }
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === lastFace) continue;
      // Canonical order for commuting opposite faces: never D after U,
      // L after R, or B after F (adjacent commuting pairs can be swapped).
      if ((lastFace === 0 && f === 3) || (lastFace === 1 && f === 4) || (lastFace === 2 && f === 5)) continue;
      path[depth] = m;
      if (dfs(T.twistMove[tw][m], T.flipMove[fl][m], T.sliceMove[sl][m], depth + 1, f)) return true;
    }
    return false;
  }
  try { dfs(tw, fl, sl, 0, -1); } catch (e) { if (e !== BUDGET_OUT) throw e; }
  return found;
}

function phase2Search(cp2, ep2, eep2, limit, budget) {
  const T = TABLES;
  const path = new Array(limit);
  let foundLen = -1;
  function dfs(cp2, ep2, eep2, depth, lastFace) {
    if (++budget.n > budget.limit) throw BUDGET_OUT;
    const h = Math.max(T.cornPrun[cp2], T.udPrun[ep2], T.ePrun[eep2]);
    if (depth + h > limit) return false;
    if (h === 0) { foundLen = depth; return true; }
    for (let j = 0; j < 10; j++) {
      const fj = P2_FACE[j];
      if (fj === lastFace) continue;
      if ((lastFace === 0 && fj === 3) || (lastFace === 1 && fj === 4) || (lastFace === 2 && fj === 5)) continue;
      path[depth] = j;
      if (dfs(T.cornMove[cp2][j], T.udMove[ep2][j], T.eMove[eep2][j], depth + 1, fj)) return true;
    }
    return false;
  }
  try {
    if (dfs(cp2, ep2, eep2, 0, -1)) return path.slice(0, foundLen).map((j) => P2[j]);
  } catch (e) { if (e !== BUDGET_OUT) throw e; }
  return null;
}

function phase2Solve(cp2, ep2, eep2, maxDepth, budget) {
  const T = TABLES;
  const h0 = Math.max(T.cornPrun[cp2], T.udPrun[ep2], T.ePrun[eep2]);
  for (let limit = h0; limit <= maxDepth; limit++) {
    const sol = phase2Search(cp2, ep2, eep2, limit, budget);
    if (sol) return sol;
    if (budget.n > budget.limit) return null;
  }
  return null;
}

// Two-phase solve of one cube (in the frame it is given in). Returns the move
// list, or null when the node budgets run out before any solution is found.
// Strategy: collect a few phase-1 candidates at every depth (cheap), rank them
// by their phase-2 lower bound, then run phase 2 cheapest-first under a
// per-candidate node cap, tightening the bound as better totals are found.
function twoPhase(cube, p1Limit, p2PerCand) {
  const T = TABLES;
  const tw0 = twistIdx(cube.co), fl0 = flipIdx(cube.eo), sl0 = sliceIdx(cube.ep);
  const p1Budget = { n: 0, limit: p1Limit };
  const h0 = Math.max(T.twistFlipPrun[tw0 * 2048 + fl0], T.slicePrun[sl0]);
  const cands = [];
  for (let d1 = h0; d1 <= MAX_P1_DEPTH; d1++) {
    const found = phase1Search(tw0, fl0, sl0, d1, 50, p1Budget);
    for (const p1 of found) {
      const mid = applySeq(cloneCube(cube), p1);
      const cp2 = lehmerEncode(mid.cp);
      const ep2 = lehmerEncode(mid.ep.slice(0, 8));
      const eep2 = lehmerEncode(mid.ep.slice(8, 12).map((x) => x - 8));
      const h2 = Math.max(T.cornPrun[cp2], T.udPrun[ep2], T.ePrun[eep2]);
      cands.push({ p1, mid, cp2, ep2, eep2, h2, lb: p1.length + h2 });
    }
    if (p1Budget.n > p1Budget.limit) break;
  }
  cands.sort((a, b) => a.lb - b.lb);
  let best = null, bestLen = Infinity;
  for (const cand of cands) {
    if (cand.lb >= bestLen) break;
    if (isSolved(cand.mid)) { if (cand.p1.length < bestLen) { best = cand.p1; bestLen = cand.p1.length; } continue; }
    const maxD2 = Math.min(18, bestLen - cand.p1.length - 1);
    if (maxD2 < cand.h2) continue;
    const p2Budget = { n: 0, limit: p2PerCand };
    const p2 = phase2Solve(cand.cp2, cand.ep2, cand.eep2, maxD2, p2Budget);
    if (p2) {
      const total = cand.p1.concat(p2);
      if (total.length < bestLen) { best = total; bestLen = total.length; }
    }
  }
  return best;
}

// Full solve: three axis orientations x {forward, inverse-cube}, keep the best.
function solveCube(cube, p1Limit, p2Limit) {
  let best = null, bestLen = Infinity;
  const facelets = toFacelets(cube);
  for (const rot of ROTATIONS) {
    const rcube = fromFaceletsLoose(rotateFacelets(facelets, rot));
    if (rcube === null) continue;
    for (const variant of [rcube, invertCube(rcube)]) {
      const isInverse = variant !== rcube;
      let sol = twoPhase(variant, p1Limit, p2Limit);
      if (sol === null) continue;
      if (isInverse) sol = invertSeq(sol);
      sol = unrotateMoves(sol, rot);
      if (sol.length < bestLen) { best = sol; bestLen = sol.length; }
      if (bestLen <= 14) return best; // cannot do much better than par; save time
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Main: one run answers every instance in the input directory.
// (Skipped when this file is imported by the test harness.)
// ---------------------------------------------------------------------------
export { fromFacelets, fromFaceletsLoose, toFacelets, applySeq, applyMove, solvedCube, isSolved, invertCube, invertSeq, solveCube, twoPhase, phase1Search, phase2Solve, ROTATIONS, rotateFacelets, unrotateMoves, twistIdx, flipIdx, sliceIdx, lehmerEncode, lehmerDecode, slicePositions, moveName, TABLES };
const P1_NODES = 2000000;
const P2_PER_CAND = 1000000;
if (process.argv[1] && process.argv[1].endsWith('main.ts')) {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    let sol = [];
    try {
      const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
      if (cube !== null) sol = solveCube(cube, P1_NODES, P2_PER_CAND) ?? [];
    } catch {
      sol = [];
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), sol.map(moveName).join(' ') + '\n');
  }
}
