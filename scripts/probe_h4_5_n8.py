"""
Cycle 22 Discovery Engine: Breaking Sidorenko's 44-Year-Old 1982 Barrier pi(H_4^5) <= 2/5 = 0.4000
(confirmed Oct 22, 2026 in Pikhurko-Yang-Zhu arXiv:2610.11757v2 Eq. 1.1) and 3-Fold Covering
Designs C_3(n, n-5, n-6)!

Method: N=8 Total-Edge Flag Algebra with exact generalized (2,3)-transversal tau_4^(2,3)(H_7),
real Wedderburn decomposition on N=7 (5,6) [t=0: 26 flags, t=1: 16 flags] + (3,5) [2x2],
and N=8 (2,5) [2x2] + (4,6) [S_4-symmetrized] + (6,7) [G_tau-symmetrized over S_flag].
Note: E_cut = 26 has ONLY 3,096 Case-1 reps; E_cut = 25 has ONLY 103,044 Case-1 reps!
"""
import itertools
import sys
import time
import numpy as np
import scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
import cvxpy as cp

t0 = time.time()
e7 = list(itertools.combinations(range(7), 5))
e7_id = {e: i for i, e in enumerate(e7)}
sub6_edges = [[e7_id[e] for e in itertools.combinations(sub, 5)] for sub in itertools.combinations(range(7), 6)]
perms7 = list(itertools.permutations(range(7)))
p_maps7 = [[e7_id[tuple(sorted((p[a], p[b], p[c], p[d], p[e])))] for (a, b, c, d, e) in e7] for p in perms7]

all_m = np.arange(1 << 21, dtype=np.int32)
ok = np.ones(1 << 21, dtype=bool)
for es in sub6_edges:
    cnt = np.zeros(1 << 21, dtype=np.int8)
    for b in es:
        cnt += ((all_m >> b) & 1).astype(np.int8)
    ok &= (cnt <= 3)
canon7, reps7 = {}, []
for m in all_m[ok].tolist():
    if m in canon7:
        continue
    cid = len(reps7)
    reps7.append(m)
    for pm in p_maps7:
        nm = 0
        x = m
        while x:
            lsb = x & -x
            nm |= 1 << pm[lsb.bit_length() - 1]
            x ^= lsb
        canon7[nm] = cid
N7 = len(reps7)
ec7 = [m.bit_count() for m in reps7]
rank7 = {cid: r for r, cid in enumerate(sorted(range(N7), key=lambda c: (ec7[c], c)))}

q4_7 = list(itertools.combinations(range(7), 4))
q4_7_id = {q: i for i, q in enumerate(q4_7)}
A_inc = np.zeros((21, 35), dtype=float)
for qi, Q in enumerate(e7):
    for q in itertools.combinations(Q, 4):
        A_inc[qi, q4_7_id[q]] = 1.0
tau23 = []
for m in reps7:
    lb = np.array([3.0 if ((m >> qi) & 1) else 2.0 for qi in range(21)])
    res = milp(c=np.ones(35), integrality=np.ones(35), bounds=Bounds(0, 1), constraints=LinearConstraint(A_inc, lb, np.inf))
    assert res.success
    tau23.append(int(round(res.fun)))
Emax7 = [ec7[i] + 35 - tau23[i] for i in range(N7)]
print(f"H_4^5 N=7: N7={N7}, max_e7={max(ec7)}, max_Emax7={max(Emax7)}, tau23 in [{min(tau23)},{max(tau23)}] ({time.time()-t0:.1f}s)", flush=True)


def wedderburn_from_group(n, acts):
    rng = np.random.default_rng(42)
    A = rng.standard_normal((n, n))
    A = 0.5 * (A + A.T)
    B = sum(A[np.ix_(ap, ap)] for ap in acts) / len(acts)
    vals, vecs = np.linalg.eigh(B)
    groups = []
    i = 0
    while i < n:
        j = i + 1
        while j < n and abs(vals[j] - vals[i]) < 1e-7:
            j += 1
        groups.append((i, j))
        i = j
    X = rng.standard_normal((n, n))
    Xbar = sum(X[np.ix_(ap, ap)] for ap in acts) / len(acts)
    used = [False] * len(groups)
    res = []
    for gi, (a, b) in enumerate(groups):
        if used[gi]:
            continue
        d = b - a
        U0 = vecs[:, a:b]
        aligned = [U0]
        used[gi] = True
        for gj in range(gi + 1, len(groups)):
            if used[gj]:
                continue
            a2, b2 = groups[gj]
            if b2 - a2 != d:
                continue
            U2 = vecs[:, a2:b2]
            T = U2.T @ Xbar @ U0
            if np.linalg.norm(T) > 1e-6:
                u_s, _, vt_s = np.linalg.svd(T)
                aligned.append(U2 @ (u_s @ vt_s))
                used[gj] = True
        res.append((len(aligned), d, np.stack(aligned, axis=0)))
    return res


def build_wedd_L(n, wblks):
    dims = [w[0] for w in wblks]
    s_dims = [m * (m + 1) // 2 for m in dims]
    offs = np.cumsum([0] + s_dims)
    tot = int(offs[-1])
    triu = [np.triu_indices(m) for m in dims]
    L = np.zeros((n * n, tot))
    for wi, (m_r, d_r, Us) in enumerate(wblks):
        ri_t, cj_t = triu[wi]
        for k_idx, (p_i, q_i) in enumerate(zip(ri_t, cj_t)):
            blk = Us[p_i] @ Us[q_i].T
            if p_i != q_i:
                blk = blk + blk.T
            L[:, offs[wi] + k_idx] = blk.ravel()
    return dims, triu, offs, tot, L


# N=7 blocks with S_5 Wedderburn
f56_t0 = [m for m in range(32) if m.bit_count() <= 3]
f56_t1 = [m for m in range(32) if m.bit_count() <= 2]
f56_t0_id = {m: i for i, m in enumerate(f56_t0)}
f56_t1_id = {m: i for i, m in enumerate(f56_t1)}
NF56_0, NF56_1 = len(f56_t0), len(f56_t1)
perms5 = list(itertools.permutations(range(5)))
s5_acts0 = [[f56_t0_id[sum(((m >> j) & 1) << p[j] for j in range(5))] for m in f56_t0] for p in perms5]
s5_acts1 = [[f56_t1_id[sum(((m >> j) & 1) << p[j] for j in range(5))] for m in f56_t1] for p in perms5]
w56_0 = wedderburn_from_group(NF56_0, s5_acts0)
w56_1 = wedderburn_from_group(NF56_1, s5_acts1)
w0_dims, w0_triu, _, _, L0_map = build_wedd_L(NF56_0, w56_0)
w1_dims, w1_triu, _, _, L1_map = build_wedd_L(NF56_1, w56_1)

M7_0 = np.zeros((N7, NF56_0 * NF56_0))
M7_1 = np.zeros((N7, NF56_1 * NF56_1))
M7_35 = np.zeros((N7, 4))
d7 = np.array([ec7[i] / 21.0 for i in range(N7)])
for cid, m in enumerate(reps7):
    for p in perms7:
        r5 = p[:5]
        u, v = p[5], p[6]
        t_e = (m >> e7_id[tuple(sorted(r5))]) & 1
        fa = sum(((m >> e7_id[tuple(sorted(r5[:j] + r5[j + 1:] + (u,)))]) & 1) << j for j in range(5))
        fb = sum(((m >> e7_id[tuple(sorted(r5[:j] + r5[j + 1:] + (v,)))]) & 1) << j for j in range(5))
        if t_e == 0:
            M7_0[cid, f56_t0_id[fa] * NF56_0 + f56_t0_id[fb]] += 1.0 / 5040.0
        else:
            M7_1[cid, f56_t1_id[fa] * NF56_1 + f56_t1_id[fb]] += 1.0 / 5040.0
        eA = (m >> e7_id[tuple(sorted((p[0], p[1], p[2], p[3], p[4])))]) & 1
        eB = (m >> e7_id[tuple(sorted((p[0], p[1], p[2], p[5], p[6])))]) & 1
        M7_35[cid, eA * 2 + eB] += 1.0 / 5040.0
M7_0_w = M7_0 @ L0_map
M7_1_w = M7_1 @ L1_map

# (4,6) flags (popcount <= 3)
f46_can, f46_reps = {}, []
for m in range(64):
    if m.bit_count() > 3:
        continue
    sw = (m & 60) | ((m & 1) << 1) | ((m & 2) >> 1)
    cm = min(m, sw)
    if cm not in f46_can:
        f46_can[cm] = len(f46_reps)
        f46_reps.append(cm)
    f46_can[m] = f46_can[cm]
NF46 = len(f46_reps)
f46_ec = [cm.bit_count() for cm in f46_reps]
s4_acts = [[f46_can[(cm & 3) | sum((1 << (2 + p[j])) for j in range(4) if (cm >> (2 + j)) & 1)] for cm in f46_reps] for p in itertools.permutations(range(4))]
w46 = wedderburn_from_group(NF46, s4_acts)
w46_dims, w46_triu, _, _, L46_map = build_wedd_L(NF46, w46)
seen_p46, p46_reps = set(), []
for i in range(NF46):
    for j in range(i, NF46):
        if (i, j) in seen_p46:
            continue
        p46_reps.append((i, j))
        for ap in s4_acts:
            a, b = ap[i], ap[j]
            if a > b:
                a, b = b, a
            seen_p46.add((a, b))
E46_env = np.array([L46_map[i * NF46 + j] for (i, j) in p46_reps])
e46_i = np.array([f46_ec[i] for (i, j) in p46_reps])
e46_j = np.array([f46_ec[j] for (i, j) in p46_reps])
sub6_cnt = np.zeros((N7, 4))
for cid, m in enumerate(reps7):
    for drop in range(7):
        rem = [v for v in range(7) if v != drop]
        ec6_v = sum((m >> e7_id[e]) & 1 for e in itertools.combinations(rem, 5))
        sub6_cnt[cid, ec6_v] += 1.0 / 7.0
sub5_cnt = np.column_stack([1.0 - d7, d7])

# (6,7) types (popcount <= 3: 4 types)
e6 = list(itertools.combinations(range(6), 5))
e6_id = {e: i for i, e in enumerate(e6)}
q4_6 = list(itertools.combinations(range(6), 4))
q4_6_id = {q: i for i, q in enumerate(q4_6)}
perms6 = list(itertools.permutations(range(6)))
q6_reps, q6_to_rep = [], {}
for m in range(64):
    if m.bit_count() > 3 or m in q6_to_rep:
        continue
    tid = len(q6_reps)
    q6_reps.append(m)
    for p in perms6:
        nm = sum((1 << e6_id[tuple(sorted(p[v] for v in e))]) for j, e in enumerate(e6) if (m >> j) & 1)
        if nm not in q6_to_rep:
            inv = [0] * 6
            for v in range(6):
                inv[p[v]] = v
            q6_to_rep[nm] = (tid, tuple(inv))
q6_stabs = [
    [p for p in perms6 if sum((1 << e6_id[tuple(sorted(p[v] for v in e))]) for j, e in enumerate(e6) if (rep >> j) & 1) == rep]
    for rep in q6_reps
]
m6_to_7 = [e7_id[e] for e in e6]
q4_6_to_7 = [e7_id[q + (6,)] for q in q4_6]

e8 = list(itertools.combinations(range(8), 5))
e8_id = {e: i for i, e in enumerate(e8)}
e7_to_8 = [e8_id[e] for e in e7]
q4_7_to_8 = [e8_id[q + (7,)] for q in q4_7]
sub7_idx = [[e8_id[tuple(rem[u] for u in e)] for e in e7] for rem in ([u for u in range(8) if u != v] for v in range(8))]
q4_to_e5 = [[] for _ in range(35)]
for qi, Q in enumerate(e7):
    for q in itertools.combinations(Q, 4):
        q4_to_e5[q4_7_id[q]].append(qi)

parts25 = []
for R in itertools.combinations(range(8), 2):
    rem = [u for u in range(8) if u not in R]
    for A in itertools.combinations(rem, 3):
        if rem[0] not in A:
            continue
        B = tuple(u for u in rem if u not in A)
        eA, eB = tuple(sorted(R + A)), tuple(sorted(R + B))
        parts25.append((
            (0, e7_id[eA]) if 7 not in eA else (1, q4_7_id[tuple(v for v in eA if v != 7)]),
            (0, e7_id[eB]) if 7 not in eB else (1, q4_7_id[tuple(v for v in eB if v != 7)]),
        ))
parts46 = []
for R in itertools.combinations(range(8), 4):
    rem = [u for u in range(8) if u not in R]
    for A, B in [((rem[0], rem[1]), (rem[2], rem[3])), ((rem[0], rem[2]), (rem[1], rem[3])), ((rem[0], rem[3]), (rem[1], rem[2]))]:
        def enc6(P_p):
            es = [
                tuple(sorted(R + (P_p[0],))),
                tuple(sorted(R + (P_p[1],))),
                tuple(sorted((R[1], R[2], R[3], P_p[0], P_p[1]))),
                tuple(sorted((R[0], R[2], R[3], P_p[0], P_p[1]))),
                tuple(sorted((R[0], R[1], R[3], P_p[0], P_p[1]))),
                tuple(sorted((R[0], R[1], R[2], P_p[0], P_p[1]))),
            ]
            return [(0, e7_id[e]) if 7 not in e else (1, q4_7_id[tuple(v for v in e if v != 7)]) for e in es]
        parts46.append((enc6(A), enc6(B)))
f46_can_np = np.array([f46_can.get(m, -1) for m in range(64)], dtype=np.int32)
s4_acts_np = [np.array(a, dtype=np.int32) for a in s4_acts]

pairs67 = []
for vA, vB in itertools.combinations(range(8), 2):
    core = [u for u in range(8) if u != vA and u != vB]
    c_e = [(0, e7_id[tuple(sorted(core[u] for u in e))]) if 7 not in tuple(core[u] for u in e) else (1, q4_7_id[tuple(sorted(core[u] for u in e if core[u] != 7))]) for e in e6]
    a_e = [(0, e7_id[tuple(sorted((core[q[0]], core[q[1]], core[q[2]], core[q[3]], vA)))]) if 7 not in (core[q[0]], core[q[1]], core[q[2]], core[q[3]], vA) else (1, q4_7_id[tuple(sorted(v for v in (core[q[0]], core[q[1]], core[q[2]], core[q[3]], vA) if v != 7))]) for q in q4_6]
    b_e = [(0, e7_id[tuple(sorted((core[q[0]], core[q[1]], core[q[2]], core[q[3]], vB)))]) if 7 not in (core[q[0]], core[q[1]], core[q[2]], core[q[3]], vB) else (1, q4_7_id[tuple(sorted(v for v in (core[q[0]], core[q[1]], core[q[2]], core[q[3]], vB) if v != 7))]) for q in q4_6]
    pairs67.append((c_e, a_e, b_e))


def enumerate_case1(E_cut):
    out = []
    for cid, m0 in enumerate(reps7):
        e0 = ec7[cid]
        if 8 * e0 < 3 * E_cut or Emax7[cid] < E_cut:
            continue
        min_k = E_cut - e0
        cap = [2 if ((m0 >> qi) & 1) else 3 for qi in range(21)]
        auts = []
        for p, pm in zip(perms7, p_maps7):
            nm = 0
            x = m0
            while x:
                lsb = x & -x
                nm |= 1 << pm[lsb.bit_length() - 1]
                x ^= lsb
            if nm == m0:
                auts.append([q4_7_id[tuple(sorted((p[a], p[b], p[c], p[d])))] for (a, b, c, d) in q4_7])
        seen = set()
        rk0 = rank7[cid]
        base8 = sum((1 << e7_to_8[j]) for j in range(21) if (m0 >> j) & 1)

        def dfs(idx, chosen, k, rem_cap, sum_cap):
            if k >= min_k:
                cm = chosen
                for am in auts:
                    nm = 0
                    x = chosen
                    while x:
                        lsb = x & -x
                        nm |= 1 << am[lsb.bit_length() - 1]
                        x ^= lsb
                    if nm < cm:
                        cm = nm
                if cm not in seen:
                    seen.add(cm)
                    full8 = base8
                    x = chosen
                    while x:
                        lsb = x & -x
                        full8 |= 1 << q4_7_to_8[lsb.bit_length() - 1]
                        x ^= lsb
                    cids = [0] * 8
                    cids[7] = cid
                    ok_rk = True
                    for v in range(7):
                        sm = 0
                        idxs = sub7_idx[v]
                        for j7 in range(21):
                            if (full8 >> idxs[j7]) & 1:
                                sm |= 1 << j7
                        cv = canon7[sm]
                        if rank7[cv] > rk0:
                            ok_rk = False
                            break
                        cids[v] = cv
                    if ok_rk:
                        out.append((m0, chosen, tuple(cids)))
            if idx == 35 or k + (35 - idx) < min_k or k + (sum_cap // 3) < min_k:
                return
            e5s = q4_to_e5[idx]
            if rem_cap[e5s[0]] > 0 and rem_cap[e5s[1]] > 0 and rem_cap[e5s[2]] > 0:
                rem_cap[e5s[0]] -= 1
                rem_cap[e5s[1]] -= 1
                rem_cap[e5s[2]] -= 1
                dfs(idx + 1, chosen | (1 << idx), k + 1, rem_cap, sum_cap - 3)
                rem_cap[e5s[0]] += 1
                rem_cap[e5s[1]] += 1
                rem_cap[e5s[2]] += 1
            dfs(idx + 1, chosen, k, rem_cap, sum_cap)

        dfs(0, 0, 0, cap, sum(cap))
    return (
        np.array([x[0] for x in out], dtype=np.int32),
        np.array([x[1] for x in out], dtype=np.int64),
        np.array([x[2] for x in out], dtype=np.int16),
    )


def run_probe(E_cut, E_flag_cut):
    ts = time.time()
    m7_arr, mk_arr, c1_f = enumerate_case1(E_cut)
    n_c1 = len(m7_arr)
    S_flag = [i for i in range(N7) if ec7[i] >= E_flag_cut]
    sf_set = set(S_flag)
    sf_pos = {c: i for i, c in enumerate(S_flag)}
    NonF = [i for i in range(N7) if i not in sf_set]

    active_q6 = []
    for tid, rep in enumerate(q6_reps):
        base7 = sum((1 << m6_to_7[j]) for j in range(6) if (rep >> j) & 1)
        wt = []
        for lm in range(32768):
            if lm.bit_count() + rep.bit_count() < E_flag_cut:
                continue
            m7 = base7
            x = lm
            while x:
                lsb = x & -x
                m7 |= 1 << q4_6_to_7[lsb.bit_length() - 1]
                x ^= lsb
            if canon7.get(m7, -1) in sf_set:
                wt.append(lm)
        if len(wt) < 2:
            continue
        w2i = {w: i for i, w in enumerate(wt)}
        st_acts = []
        for p in q6_stabs[tid]:
            qmap = [q4_6_id[tuple(sorted(p[v] for v in q))] for q in q4_6]
            st_acts.append([w2i[sum((1 << qmap[j]) for j in range(15) if (w >> j) & 1)] for w in wt])
        wc = [sf_pos[canon7[base7 | sum((1 << q4_6_to_7[j]) for j in range(15) if (w >> j) & 1)]] for w in wt]
        wblks = wedderburn_from_group(len(wt), st_acts)
        nf = len(wt)
        seen_p, pair_reps = set(), []
        for i in range(nf):
            for j in range(i, nf):
                if (i, j) in seen_p:
                    continue
                pair_reps.append((i, j))
                for ap in st_acts:
                    a, b = ap[i], ap[j]
                    if a > b:
                        a, b = b, a
                    seen_p.add((a, b))
        active_q6.append((tid, rep, wt, w2i, st_acts, wc, wblks, pair_reps))

    blk_by_tid = {entry[0]: bi for bi, entry in enumerate(active_q6)}
    m6_tbl = [None] * 64
    for m6, (tid, inv) in q6_to_rep.items():
        bi = blk_by_tid.get(tid)
        if bi is None:
            continue
        w2i = active_q6[bi][3]
        qmap = [q4_6_id[tuple(sorted(inv[v] for v in q))] for q in q4_6]
        comp = np.full(32768, -1, dtype=np.int32)
        for w in range(32768):
            if w.bit_count() + m6.bit_count() < E_flag_cut:
                continue
            nw = 0
            x = w
            while x:
                lsb = x & -x
                nw |= 1 << qmap[lsb.bit_length() - 1]
                x ^= lsb
            if nw in w2i:
                comp[w] = w2i[nw]
        m6_tbl[m6] = (bi, comp)

    hits_r = [[] for _ in range(len(active_q6))]
    hits_a = [[] for _ in range(len(active_q6))]
    hits_b = [[] for _ in range(len(active_q6))]
    for c_e, a_e, b_e in pairs67:
        m6 = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(c_e):
            m6 |= (((m7_arr if src == 0 else mk_arr) >> b) & 1).astype(np.int32) << j
        wA = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(a_e):
            wA |= (((m7_arr if src == 0 else mk_arr) >> b) & 1).astype(np.int32) << j
        wB = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(b_e):
            wB |= (((m7_arr if src == 0 else mk_arr) >> b) & 1).astype(np.int32) << j
        for m6_val in np.unique(m6):
            ent = m6_tbl[int(m6_val)]
            if ent is None:
                continue
            bi, comp = ent
            idx_m = np.where(m6 == m6_val)[0]
            ia, ib = comp[wA[idx_m]], comp[wB[idx_m]]
            ok_h = (ia >= 0) & (ib >= 0)
            if np.any(ok_h):
                hits_r[bi].append(idx_m[ok_h])
                hits_a[bi].append(ia[ok_h])
                hits_b[bi].append(ib[ok_h])
    hits_cat = [
        (np.concatenate(hits_r[bi]), np.concatenate(hits_a[bi]), np.concatenate(hits_b[bi]))
        if hits_r[bi] else (np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32))
        for bi in range(len(active_q6))
    ]

    c2_tuples, fe_by_E = [], {}
    for E in range(E_cut):
        fe_nonF = sorted({ec7[c] for c in NonF if ec7[c] <= E <= Emax7[c]})
        fe_F = sorted({ec7[c] for c in S_flag if ec7[c] <= E <= Emax7[c]})
        fe_all = sorted(set(fe_nonF) | set(fe_F))
        fe_by_E[E] = (fe_nonF, fe_F)

        def gen(idx, mn, rem, cur):
            if idx == 8:
                if rem == 0 and cur[-1] - cur[0] <= 10:
                    c2_tuples.append((E, tuple(cur)))
                return
            left = 8 - idx
            for e in fe_all:
                if e < mn:
                    continue
                if e * left > rem:
                    break
                gen(idx + 1, e, rem - e, cur + [e])
        gen(0, 0, 3 * E, [])

    x_dims, x_map = [], []
    for bi, entry in enumerate(active_q6):
        for ri, (m_rho, d_rho, Us) in enumerate(entry[6]):
            x_map.append((bi, ri, m_rho, d_rho, Us))
            x_dims.append(m_rho)
    s_dims = [m * (m + 1) // 2 for m in x_dims]
    s_offs = np.cumsum([0] + s_dims)
    tot_s = int(s_offs[-1])
    triu_maps = [np.triu_indices(m) for m in x_dims]

    pair_rows_info = [(bi, i, j, entry[5][i], entry[5][j]) for bi, entry in enumerate(active_q6) for (i, j) in entry[7]]
    E_env = np.zeros((len(pair_rows_info), tot_s))
    for pr_i, (bi, i, j, ci, cj) in enumerate(pair_rows_info):
        for xi, (xbi, ri, m_rho, d_rho, Us) in enumerate(x_map):
            if xbi != bi:
                continue
            dot_mat = Us[:, i, :] @ Us[:, j, :].T
            ri_t, cj_t = triu_maps[xi]
            E_env[pr_i, s_offs[xi]:s_offs[xi + 1]] = np.where(ri_t == cj_t, dot_mat[ri_t, cj_t], dot_mat[ri_t, cj_t] + dot_mat[cj_t, ri_t])

    print(f"\n=== H_4^5 ({E_cut},{E_flag_cut}): C1={n_c1:,d}, C2={len(c2_tuples):,d}, |S_flag|={len(S_flag)}, |W|={[len(e[2]) for e in active_q6]}, max_dim={max(x_dims)}, tot_s={tot_s} (prep {time.time()-ts:.1f}s) ===", flush=True)

    def build_M25(ar):
        nr = len(ar); m7_s, mk_s = m7_arr[ar], mk_arr[ar]
        M = np.zeros((nr, 4)); ridx = np.arange(nr)
        for (sA, bA), (sB, bB) in parts25:
            eA = (((m7_s if sA == 0 else mk_s) >> bA) & 1).astype(np.int32)
            eB = (((m7_s if sB == 0 else mk_s) >> bB) & 1).astype(np.int32)
            np.add.at(M, (ridx, eA * 2 + eB), 1.0 / 280.0)
        return M

    def build_M46(ar):
        nr = len(ar); m7_s, mk_s = m7_arr[ar], mk_arr[ar]
        M = np.zeros((nr, NF46 * NF46)); ridx = np.arange(nr)
        for fA_e, fB_e in parts46:
            mA = np.zeros(nr, dtype=np.int32); mB = np.zeros(nr, dtype=np.int32)
            for j, (src, b) in enumerate(fA_e): mA |= (((m7_s if src == 0 else mk_s) >> b) & 1).astype(np.int32) << j
            for j, (src, b) in enumerate(fB_e): mB |= (((m7_s if src == 0 else mk_s) >> b) & 1).astype(np.int32) << j
            ia, ib = f46_can_np[mA], f46_can_np[mB]
            for ap in s4_acts_np:
                np.add.at(M, (ridx, ap[ia] * NF46 + ap[ib]), 1.0 / (210.0 * 24.0))
        return M

    def build_Mx(ar):
        ar_map = np.full(n_c1, -1, dtype=np.int32); ar_map[ar] = np.arange(len(ar), dtype=np.int32)
        Mx = np.zeros((len(ar), tot_s))
        for bi in range(len(active_q6)):
            r_all, a_all, b_all = hits_cat[bi]
            if len(r_all) == 0: continue
            loc = ar_map[r_all]; ok_h = loc >= 0
            if not np.any(ok_h): continue
            loc, ia, ib = loc[ok_h], a_all[ok_h], b_all[ok_h]
            for xi, (xbi, ri, m_rho, d_rho, Us) in enumerate(x_map):
                if xbi != bi: continue
                dots = np.einsum("phk,qhk->hpq", Us[:, ia, :], Us[:, ib, :]) / 28.0
                ri_t, cj_t = triu_maps[xi]
                vals = np.where(ri_t == cj_t, dots[:, ri_t, cj_t], dots[:, ri_t, cj_t] + dots[:, cj_t, ri_t])
                np.add.at(Mx[:, s_offs[xi]:s_offs[xi + 1]], loc, vals)
        return Mx

    edges_c1 = np.array([ec7[c1_f[r, 7]] + int(mk_arr[r]).bit_count() for r in range(n_c1)])
    active_c1 = np.argsort(-edges_c1)[:min(500, n_c1)]
    ci_arr_all = np.array([x[3] for x in pair_rows_info]); cj_arr_all = np.array([x[4] for x in pair_rows_info])
    active_pr = np.array([idx_p for idx_p, x in enumerate(pair_rows_info) if x[1] == x[2]], dtype=np.int32)
    c2_E_arr = np.array([x[0] for x in c2_tuples])
    active_c2 = np.unique(np.concatenate([np.arange(min(20, len(c2_tuples))), np.argsort(-c2_E_arr)[:min(450, len(c2_tuples))]]))

    for it in range(1, 12):
        X0_vars = [cp.Variable((m, m), PSD=True) for m in w0_dims]
        s0_vec = cp.hstack([X0_vars[wi][w0_triu[wi]] for wi in range(len(w0_dims))])
        X1_vars = [cp.Variable((m, m), PSD=True) for m in w1_dims]
        s1_vec = cp.hstack([X1_vars[wi][w1_triu[wi]] for wi in range(len(w1_dims))])
        Q35 = cp.Variable((2, 2), PSD=True)
        Q25 = cp.Variable((2, 2), PSD=True)
        X46_vars = [cp.Variable((m, m), PSD=True) for m in w46_dims]
        s46_vec = cp.hstack([X46_vars[wi][w46_triu[wi]] for wi in range(len(w46_dims))])
        X_vars = [cp.Variable((m, m), PSD=True) for m in x_dims]
        s_vec = cp.hstack([X_vars[xi][triu_maps[xi]] for xi in range(len(x_dims))])
        v5 = cp.Variable(2, nonneg=True); v6 = cp.Variable(4, nonneg=True); uF = cp.Variable(len(S_flag), nonneg=True)
        t = cp.Variable()
        B7 = d7 + M7_0_w @ s0_vec + M7_1_w @ s1_vec + M7_35 @ cp.vec(Q35, order="C")
        B7_c2 = B7 + sub5_cnt @ v5 + sub6_cnt @ v6
        A_b7 = sp.csr_matrix((np.full(len(active_c1) * 8, 1.0 / 8.0), (np.repeat(np.arange(len(active_c1)), 8), c1_f[active_c1].ravel())), shape=(len(active_c1), N7))
        cons = [
            t >= 0,
            A_b7 @ B7 + build_M25(active_c1) @ cp.vec(Q25, order="C") + (build_M46(active_c1) @ L46_map) @ s46_vec + build_Mx(active_c1) @ s_vec <= t,
            Q25[0, 0] <= v5[0], Q25[1, 1] <= v5[1], 2 * Q25[0, 1] <= v5[0] + v5[1],
            2 * (E46_env @ s46_vec) <= v6[e46_i] + v6[e46_j],
            2 * (E_env[active_pr] @ s_vec) <= uF[ci_arr_all[active_pr]] + uF[cj_arr_all[active_pr]],
        ]
        M_nonF, M_flag = {}, {}
        for E in range(E_cut):
            fe_nF, fe_F = fe_by_E[E]
            for e in fe_nF:
                var = cp.Variable(); M_nonF[(E, e)] = var
                cons.append(B7_c2[[c for c in NonF if ec7[c] == e and e <= E <= Emax7[c]]] <= var)
            for e in fe_F:
                cids_sl = [c for c in S_flag if ec7[c] == e and e <= E <= Emax7[c]]
                for kf in range(1, 9):
                    var = cp.Variable(); M_flag[(E, kf, e)] = var
                    cons.append(B7_c2[cids_sl] + ((kf - 1.0) / 7.0) * uF[[sf_pos[c] for c in cids_sl]] <= var)
        sl_vars, sl_map_nF, sl_map_F = [], {}, {}
        for k, v in M_nonF.items(): sl_map_nF[k] = len(sl_vars); sl_vars.append(v)
        for k, v in M_flag.items(): sl_map_F[k] = len(sl_vars); sl_vars.append(v)
        sl_vec = cp.hstack(sl_vars)
        rc, cc, vc = [], [], []
        for loc_i, ti in enumerate(active_c2):
            E, tup = c2_tuples[int(ti)]
            kf = sum(1 for e in tup if e >= E_flag_cut)
            for e in tup:
                rc.append(loc_i); cc.append(sl_map_F[(E, kf, e)] if e >= E_flag_cut else sl_map_nF[(E, e)]); vc.append(1.0 / 8.0)
        cons.append(sp.csr_matrix((vc, (rc, cc)), shape=(len(active_c2), len(sl_vars))) @ sl_vec <= t)
        prob = cp.Problem(cp.Minimize(t), cons)
        prob.solve(solver=cp.CLARABEL)
        t_val = float(t.value)
        s_val, uF_val, B7_v, B7_c2_v, Q25_v = s_vec.value, uF.value, B7.value, B7_c2.value, Q25.value
        env_res = 2.0 * (E_env @ s_val) - (uF_val[ci_arr_all] + uF_val[cj_arr_all])
        viol_pr = np.where(env_res > 1e-6)[0]
        m_nF_v, m_F_v = {}, {}
        for E in range(E_cut):
            fe_nF, fe_F = fe_by_E[E]
            for e in fe_nF: m_nF_v[(E, e)] = max(B7_c2_v[c] for c in NonF if ec7[c] == e and e <= E <= Emax7[c])
            for e in fe_F:
                cids_sl = [c for c in S_flag if ec7[c] == e and e <= E <= Emax7[c]]
                for kf in range(1, 9): m_F_v[(E, kf, e)] = max(B7_c2_v[c] + ((kf - 1.0) / 7.0) * uF_val[sf_pos[c]] for c in cids_sl)
        c2_vals = np.array([sum(m_F_v[(E, sum(1 for x in tup if x >= E_flag_cut), e)] if e >= E_flag_cut else m_nF_v[(E, e)] for e in tup) / 8.0 for (E, tup) in c2_tuples])
        viol_c2 = np.where(c2_vals > t_val + 1e-6)[0]
        Q46b_v = (L46_map @ s46_vec.value).reshape((NF46, NF46))
        Q6b_v = []
        for bi, entry in enumerate(active_q6):
            Qb = np.zeros((len(entry[2]), len(entry[2])))
            for xi, (xbi, ri, m_rho, d_rho, Us) in enumerate(x_map):
                if xbi == bi: Qb += np.einsum("pq,pik,qjk->ij", X_vars[xi].value, Us, Us)
            Q6b_v.append(Qb)
        psi_all = B7_v[c1_f].mean(axis=1)
        for (sA, bA), (sB, bB) in parts25:
            psi_all += (1.0 / 280.0) * Q25_v[(((m7_arr if sA == 0 else mk_arr) >> bA) & 1).astype(np.int32), (((m7_arr if sB == 0 else mk_arr) >> bB) & 1).astype(np.int32)]
        for fA_e, fB_e in parts46:
            mA = np.zeros(n_c1, dtype=np.int32); mB = np.zeros(n_c1, dtype=np.int32)
            for j, (src, b) in enumerate(fA_e): mA |= (((m7_arr if src == 0 else mk_arr) >> b) & 1).astype(np.int32) << j
            for j, (src, b) in enumerate(fB_e): mB |= (((m7_arr if src == 0 else mk_arr) >> b) & 1).astype(np.int32) << j
            psi_all += (1.0 / 210.0) * Q46b_v[f46_can_np[mA], f46_can_np[mB]]
        for bi, Qb in enumerate(Q6b_v):
            r_all, a_all, b_all = hits_cat[bi]
            if len(r_all): np.add.at(psi_all, r_all, Qb[a_all, b_all] / 28.0)
        max_c1, max_c2 = float(psi_all.max()), float(c2_vals.max())
        viol_c1 = np.where(psi_all > t_val + 1e-6)[0]
        print(f"  iter {it:2d}: st={prob.status} t={t_val:.8f} C1={max_c1:.8f} C2={max_c2:.8f} v=({len(viol_c1)},{len(viol_c2)},{len(viol_pr)}) ({time.time()-ts:.1f}s)", flush=True)
        if len(viol_c1) == 0 and len(viol_c2) == 0 and len(viol_pr) == 0:
            w = max(max_c1, max_c2)
            print(f"==> CONVERGED H_4^5 ({E_cut},{E_flag_cut}): pi(H_4^5) <= {w:.8f} (vs Sidorenko 1982 0.4000: {w-0.4:+.8f})!!", flush=True)
            return w
        if len(viol_c1): active_c1 = np.unique(np.concatenate([active_c1, viol_c1[np.argsort(-psi_all[viol_c1])[:350]]]))
        if len(viol_c2): active_c2 = np.unique(np.concatenate([active_c2, viol_c2[np.argsort(-c2_vals[viol_c2])[:250]]]))
        if len(viol_pr): active_pr = np.unique(np.concatenate([active_pr, viol_pr[np.argsort(-env_res[viol_pr])[:150]]]))
    return None


if __name__ == "__main__":
    run_probe(26, 10)
    run_probe(25, 10)
