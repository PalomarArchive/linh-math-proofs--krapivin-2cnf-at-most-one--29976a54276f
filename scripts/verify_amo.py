"""verify_alt.py -- independent check of PROOF.md for `krapivin-przybocki-subercaseaux-2603-28954-c6`.

Claim: every 2-CNF encoding of AtMostOne(x_1..x_n) has >= 2n + (4-eps) sqrt(n) clauses for large n
(answer = true).  The proof is an induction whose step is Proposition 7 of PROOF.md.  This script

 PART 1  runs the proof as an algorithm on many 2-CNF encodings.  Semantics are exhaustive truth
         tables stored in Python integers (no SAT solver, no numpy): for every formula produced by a
         lemma we re-check, over ALL assignments, that it encodes AMO on the stated inputs (all other
         variables existentially quantified, as in Section 0 of PROOF.md), and that at least the
         claimed number of clauses was removed.  Lemmas checked: 1 (majority), 2 (positive input
         literals), 3 (reduction R(a)), 4 (two negative occurrences), 5 (non-regular inputs),
         6 (key lemma w^2 <= k, with Claims A, B, C), 7 (gain 2w+2).
 PART 2  checks the inequalities of Lemma 8 (potential (4-eps) sqrt k) and of Remark 9.1.
 PART 3  computes the lower bound L(k) defined by the recursion of Proposition 7 and checks
         L(k) <= size of known 2-CNF encodings (so the recursion contradicts no construction) and
         L(k) >= 2k + 4 sqrt k - ln k - 51.

Exit code 0 iff every check passes.
"""
import itertools, math, random, sys
from collections import Counter

# =============================================================================== PART 1: semantics
def neg(l):
    return (l[0], 1 - l[1])

class TT:
    """Truth tables over N variables as Python ints: bit `asg` of a mask <-> assignment `asg`
    (bit v of `asg` is the value of variable v)."""
    def __init__(self, N):
        self.N = N
        self.full = (1 << (1 << N)) - 1
        self.var = []
        for v in range(N):
            mk = ((1 << (1 << v)) - 1) << (1 << v)      # one period: 2^v zeros then 2^v ones
            width = 1 << (v + 1)
            while width < (1 << N):
                mk |= mk << width
                width *= 2
            self.var.append(mk)
    def lit(self, l):
        return self.var[l[0]] if l[1] else self.full ^ self.var[l[0]]
    def formula(self, clauses):
        F = self.full
        for c in clauses:
            acc = 0
            for l in c:
                acc |= self.lit(l)
            F &= acc
        return F

_TT = {}
def tt(N):
    if N not in _TT:
        _TT[N] = TT(N)
    return _TT[N]

def input_mask(T, S, trues):
    mk = T.full
    for i in S:
        mk &= T.var[i] if i in trues else (T.full ^ T.var[i])
    return mk

def encodes_on(n, m, clauses, S):
    """Section 0: for every tau on S, (|tau| <= 1) <=> some assignment extending tau satisfies phi."""
    T = tt(n + m)
    F = T.formula(clauses)
    S = sorted(S)
    for r in range(len(S) + 1):
        for trues in itertools.combinations(S, r):
            if ((F & input_mask(T, S, set(trues))) != 0) != (r <= 1):
                return False
    return True

class Check(Exception):
    pass

def need(cond, msg):
    if not cond:
        raise Check(msg)

# =============================================================================== generators
class Builder:
    """Random 2-CNF 'at most one of these literals' gadgets: pairwise, sequential, product, grouped."""
    def __init__(self, n, rng):
        self.n, self.next, self.rng, self.cl = n, n, rng, set()
    def fresh(self):
        v = self.next; self.next += 1
        return (v, self.rng.randint(0, 1))
    def imp(self, a, b):
        self.cl.add(frozenset([neg(a), b]))
    def amo(self, L, force=None):
        k = len(L)
        if k <= 1:
            return
        opts = ["pair"] if k <= 2 else ["pair", "seq", "prod", "prod", "group", "direct"]
        method = force or self.rng.choice(opts)
        if method == "pair":
            for a, b in itertools.combinations(L, 2):
                self.imp(a, neg(b))
        elif method == "seq":
            s = [self.fresh() for _ in range(k - 1)]
            for j, a in enumerate(L):
                if j < k - 1: self.imp(a, s[j])
                if j > 0: self.imp(a, neg(s[j - 1]))
            for j in range(k - 2):
                self.imp(s[j], s[j + 1])
        elif method in ("prod", "direct"):
            p = self.rng.randint(2, max(2, math.isqrt(k) + 1))
            q = -(-k // p)
            u = [self.fresh() for _ in range(p)]
            v = [self.fresh() for _ in range(q)]
            cells = [(r, c) for r in range(p) for c in range(q)]
            self.rng.shuffle(cells)
            for a, (r, c) in zip(L, cells):
                self.imp(a, u[r]); self.imp(a, v[c])
            if method == "direct" and p >= 3:
                # hierarchical rows: rows grouped, group literals implied by the rows
                g = [self.fresh() for _ in range(2)]
                h = [self.fresh() for _ in range(-(-p // 2))]
                for r in range(p):
                    self.imp(u[r], g[r % 2]); self.imp(u[r], h[r // 2])
                self.amo(g); self.amo(h)
            else:
                self.amo(u)
            self.amo(v)
        elif method == "group":
            gsz = self.rng.randint(2, max(2, k // 2))
            groups = [L[i:i + gsz] for i in range(0, k, gsz)]
            if len(groups) == 1:
                return self.amo(L, "pair")
            g = [self.fresh() for _ in groups]
            for grp, gl in zip(groups, g):
                self.amo(grp)
                for a in grp:
                    self.imp(a, gl)
            self.amo(g)

def structured(n, rng, max_aux, top=None):
    for _ in range(2000):
        b = Builder(n, rng)
        b.amo([(i, 1) for i in range(n)], force=top)
        if b.next - n <= max_aux:
            return b.next - n, set(b.cl)
    return None

def perturb(n, m, clauses, rng, rounds):
    """Random additions (any clause of <= 2 literals, also units and positive input literals),
    deletions and re-routings, accepted only if the formula stays an encoding."""
    clauses = set(clauses)
    N = n + m
    lits = [(v, s) for v in range(N) for s in (0, 1)]
    aux = [l for l in lits if l[0] >= n]
    for _ in range(rounds):
        cand = set(clauses)
        r = rng.random()
        if r < 0.45:
            a, b = rng.choice(lits), rng.choice(lits)
            cand.add(frozenset([a, b]))
        elif r < 0.8 and clauses:
            cand.discard(rng.choice(sorted(clauses, key=sorted)))
        elif aux:
            xs = [c for c in clauses if len(c) == 2 and sum(l[0] < n for l in c) == 1]
            if not xs:
                continue
            c = rng.choice(sorted(xs, key=sorted))
            xl = next(l for l in c if l[0] < n)
            cand.discard(c); cand.add(frozenset([xl, rng.choice(aux)]))
        if cand != clauses and len(cand) <= 4 * n + 10 and encodes_on(n, m, cand, range(n)):
            clauses = cand
    return clauses

# =============================================================================== the proof as an algorithm
def step(n, m, clauses, S, stats, normalize):
    """One application of Lemmas 2-7.  Returns ('smaller', phi', S) with |phi'| < |phi|,
    or (case, phi', S') with S' a proper subset of S, or ('done', phi, S) when |S| < 4."""
    T = tt(n + m)
    S = frozenset(S)
    k = len(S)
    clauses = set(clauses)
    need(encodes_on(n, m, clauses, S), "precondition: not an encoding")
    F = T.formula(clauses)
    # ---- Lemma 2: clauses with a positive input literal
    pos = {c for c in clauses if any(v in S and s == 1 for (v, s) in c)}
    if pos:
        new = clauses - pos
        need(k < 2 or encodes_on(n, m, new, S), "LEMMA 2 FAILS")
        if k >= 2:
            stats["Lemma 2 applied"] += 1
            return "smaller", new, S
    need(not pos or k < 2, "positive literal left")
    if k < 2:
        return "done", clauses, S
    taut = {c for c in clauses if any(neg(l) in c for l in c)}
    if taut:
        return "smaller", clauses - taut, S
    need(all(len(c) >= 1 for c in clauses), "empty clause")
    # variables that are not inputs of S are auxiliary (existentially quantified)
    auxl = [(v, s) for v in range(n + m) if v not in S for s in (0, 1)]
    occ = {a: {c for c in clauses if a in c} for a in auxl}
    M = {i: F & input_mask(T, S, {i}) for i in S}
    M0 = F & input_mask(T, S, set())
    need(M0 != 0 and all(M[i] != 0 for i in S), "M_i empty")
    # monotonicity (Corollary 2.1(2)): lowering x_i keeps a model a model
    for i in S:
        need(((M[i] >> (1 << i)) & ~M0 & T.full) == 0, "monotonicity fails")
    def I(a):
        na = T.lit(neg(a))
        return frozenset(i for i in S if (M[i] & na) == 0)
    # ---- Lemma 4: an occurring auxiliary literal with <= 1 negative occurrence
    if normalize:
        for a in auxl:
            Na = occ[neg(a)]
            if not Na and occ[a]:
                new = {c for c in clauses if a not in c}
                need(encodes_on(n, m, new, S), "LEMMA 4 (N_a empty) FAILS")
                stats["Lemma 4, N_a empty"] += 1
                return "smaller", new, S
            if len(Na) == 1:
                c0 = next(iter(Na))
                rest = c0 - {neg(a)}
                new = set()
                for c in clauses:
                    if c == c0:
                        continue
                    new.add(frozenset((c - {a}) | rest) if a in c else c)
                need(len(new) <= len(clauses) - 1, "LEMMA 4 substitution did not shrink")
                need(all(len(c) <= 2 for c in new), "LEMMA 4 produced a wide clause")
                need(encodes_on(n, m, new, S), "LEMMA 4 (|N_a| = 1) FAILS")
                stats["Lemma 4, |N_a| = 1"] += 1
                return "smaller", new, S
        for a in auxl:                           # conclusion of Lemma 4 for the normalised formula
            need(not occ[a] or len(occ[neg(a)]) >= 2, "Lemma 4 conclusion fails")
            need(not I(a) or occ[a], "I(a) nonempty but a does not occur")
    if k < 4:
        return "done", clauses, S
    K = {i: {c for c in clauses if (i, 0) in c} for i in S}
    need(all(not (v < n and v not in S) or True for c in clauses for (v, s) in c), "")
    def R(case, a, Ia, claimed_gain, removed):
        """Lemma 3."""
        need(Ia == I(a), "I(a) mismatch")
        need(len(Ia) < k, "I(a) = S")
        need(len(Ia) == removed, f"{case}: |I(a)| = {len(Ia)} != {removed}")
        KI = set().union(*[K[t] for t in Ia])
        Na = occ[neg(a)]
        need(not (KI & Na), f"{case}: N_a meets K_t (disjointness of Lemma 3)")
        D = KI | Na
        new = {frozenset(c - {a}) for c in clauses if c not in D}
        need(len(new) <= len(clauses) - len(D), f"{case}: size bound of Lemma 3")
        need(encodes_on(n, m, new, S - Ia), f"LEMMA 3 FAILS in case {case}")
        if normalize:
            need(len(Na) >= 2, f"{case}: |N_a| < 2 after normalisation")
            need(len(clauses) - len(new) >= claimed_gain, f"{case}: gain < {claimed_gain}")
        else:
            need(len(KI) >= claimed_gain - 2, f"{case}: |K_I| < {claimed_gain - 2}")
        stats[case] += 1
        return case, new, S - Ia
    # ---- Lemma 5
    for i in sorted(S):
        need(len(K[i]) >= 1, "Lemma 5: K_i empty")
        need(frozenset([(i, 0)]) not in clauses, "Lemma 5: unit clause on an input")
    for i in sorted(S):
        if len(K[i]) >= 3:
            new = clauses - K[i]
            need(encodes_on(n, m, new, S - {i}), "Lemma 5 case 1 FAILS")
            stats["(A) input in >= 3 clauses"] += 1
            return "(A)", new, S - {i}
    for i in sorted(S):
        if len(K[i]) == 1:
            c = next(iter(K[i]))
            lam = next(l for l in c if l != (i, 0))
            need(lam[0] not in S, "Lemma 5 case 2: lambda is an input literal")
            Ia = I(lam)
            need(Ia == frozenset([i]), "Lemma 5 case 2: I(a) != {i}")
            return R("(A) input in 1 clause", lam, Ia, 3, 1)
    for i in sorted(S):
        xx = [c for c in K[i] if all(v in S for (v, s) in c)]
        if xx:
            need(len(xx) == 1, "Lemma 5 case 3: two input-input clauses")
            j = next(v for (v, s) in xx[0] if v != i)
            other = next(c for c in K[i] if c != xx[0])
            a = next(l for l in other if l != (i, 0))
            need(a[0] not in S, "Lemma 5 case 3: second clause not auxiliary")
            Ia = I(a)
            need(i in Ia and Ia <= frozenset([i, j]), "Lemma 5 case 3: I(a) not within {i,j}")
            if len(Ia) == 1:
                return R("(A) input-input clause, I(a)={i}", a, Ia, 4, 1)
            need(len(K[i] | K[j]) == 3, "Lemma 5 case 3: |K_i u K_j| != 3")
            return R("(B) input-input clause, I(a)={i,j}", a, Ia, 5, 2)
    # ---- regular form: Lemma 6 and Proposition 7
    for i in S:
        need(len(K[i]) == 2 and all(len(c) == 2 and sum(v in S for (v, s) in c) == 1 for c in K[i]), "not regular")
    lit2 = {i: [next(l for l in c if l != (i, 0)) for c in sorted(K[i], key=sorted)] for i in S}
    Iof = {a: I(a) for a in auxl}
    non = {a: Ia for a, Ia in Iof.items() if Ia}
    need(non, "no forced literal")
    w = min(len(Ia) for Ia in non.values())
    need(w * w <= k, f"LEMMA 6 FAILS: w = {w}, k = {k}")
    stats["Lemma 6 checked"] += 1
    stats["Lemma 6 tight (w*w = k)"] += (w * w == k)
    psi = T.formula([c for c in clauses if all(v not in S for (v, s) in c)])
    for a in sorted(a for a, Ia in non.items() if len(Ia) == w):
        Ia = non[a]
        q = {}
        for j in Ia:                                         # Claim A
            good = [p for p in lit2[j] if (psi & T.lit(p) & T.lit(neg(a))) == 0]
            need(good, "CLAIM A FAILS")
            p = good[0]
            need(Iof[p] == Ia, "consequence of Claim A fails: I(p_j) != I(a)")
            q[j] = next(l for l in lit2[j] if l != p)
            if w >= 2:
                need(len(good) == 1, "both literals of x_j force a although w >= 2")
        for j, l in itertools.combinations(sorted(Ia), 2):   # Claims B, C
            need((psi & T.lit(q[j]) & T.lit(q[l])) == 0, "CLAIM B FAILS")
            need(not (Iof[q[j]] & Iof[q[l]]), "CLAIM C FAILS")
        need(sum(len(Iof[q[j]]) for j in Ia) <= k and all(len(Iof[q[j]]) >= w for j in Ia), "counting fails")
    a = min(a for a, Ia in non.items() if len(Ia) == w)
    return R("(C) regular", a, non[a], 2 * w + 2, w)

def run_proof(n, m, clauses, stats, normalize=True):
    S = frozenset(range(n))
    clauses = set(frozenset(c) for c in clauses)
    for _ in range(100000):
        case, new, newS = step(n, m, clauses, S, stats, normalize)
        if case == "done":
            return
        if case == "smaller":
            need(len(new) < len(clauses) and newS == S, "'smaller' did not shrink")
        else:
            need(len(newS) < len(S), "no input removed")
        clauses, S = new, newS
    raise Check("no termination")

def part1():
    rng = random.Random(2603_28954)
    stats = Counter()
    # Lemma 1 on random clauses of <= 2 literals
    for _ in range(20000):
        N = rng.randint(1, 6)
        lits = [(v, s) for v in range(N) for s in (0, 1)]
        c = set(rng.sample(lits, rng.randint(1, min(2, len(lits)))))
        xs = [tuple(rng.randint(0, 1) for _ in range(N)) for _ in range(3)]
        sat = lambda x: any(x[v] == s for (v, s) in c)
        if all(sat(x) for x in xs):
            mj = tuple(int(sum(x[v] for x in xs) >= 2) for v in range(N))
            need(sat(mj), "LEMMA 1 FAILS")
    count = 0
    # fixed named encodings
    named = []
    for n in range(4, 9):
        named.append((n, 0, {frozenset([(i, 0), (j, 0)]) for i, j in itertools.combinations(range(n), 2)}))
    for n in (4, 6, 8, 9):
        for top in ("seq", "prod", "group", "direct"):
            res = structured(n, rng, 14 - n, top)
            if res:
                named.append((n, res[0], res[1]))
    # product p x q with pairwise rows / columns (exactly Chen's scheme on a full grid)
    for p, q in ((2, 2), (2, 3), (3, 3), (2, 4)):
        n = p * q; cl = set()
        for r in range(p):
            for c in range(q):
                cl.add(frozenset([(r * q + c, 0), (n + r, 1)])); cl.add(frozenset([(r * q + c, 0), (n + p + c, 1)]))
        for a, b in itertools.combinations(range(p), 2): cl.add(frozenset([(n + a, 0), (n + b, 0)]))
        for a, b in itertools.combinations(range(q), 2): cl.add(frozenset([(n + p + a, 0), (n + p + b, 0)]))
        named.append((n, p + q, cl))
    for (n, m, cl) in named:
        need(encodes_on(n, m, cl, range(n)), "named formula is not an encoding")
        run_proof(n, m, cl, stats, True); run_proof(n, m, cl, stats, False)
        count += 1
    # random structured + perturbed encodings
    target = int(sys.argv[1]) if len(sys.argv) > 1 else 260
    while count < target:
        n = rng.randint(4, 8)
        res = structured(n, rng, 13 - n, rng.choice([None, None, "prod", "direct", "group", "seq"]))
        if not res:
            continue
        m, cl = res
        if rng.random() < 0.75:
            cl = perturb(n, m, cl, rng, rng.randint(5, 50))
        need(encodes_on(n, m, cl, range(n)), "generator produced a non-encoding")
        run_proof(n, m, cl, stats, True)
        run_proof(n, m, cl, stats, False)
        count += 1
    print(f"PART 1 ok: proof-as-algorithm succeeded on {count} encodings (each run with and without Lemma-4 normalisation)")
    for key in sorted(stats):
        print(f"    {key}: {stats[key]}")
    for key in ("Lemma 2 applied", "Lemma 4, N_a empty", "Lemma 4, |N_a| = 1", "(A) input in >= 3 clauses",
                "(A) input in 1 clause", "(B) input-input clause, I(a)={i,j}", "(C) regular", "Lemma 6 checked",
                "Lemma 6 tight (w*w = k)"):
        need(stats[key] > 0, f"branch never exercised: {key}")

# =============================================================================== PART 2: Lemma 8, Remark 9.1
def part2():
    tol = 1e-12
    for eps in (1.0, 0.5, 0.25, 0.1, 0.03):
        K = max(18, math.ceil(4 / eps ** 2))
        P = lambda t: (4 - eps) * math.sqrt(t)
        ks = list(range(K, K + 4000)) + [K * 7 + 3, K * 100 + 17, 10 ** 6 + K, 10 ** 8 + K]
        for k in ks:
            need(P(k) - P(k - 1) <= 1 + tol, "Lemma 8(a)")
            need(P(k) - P(k - 2) <= 1 + tol, "Lemma 8(b)")
            ws = range(1, math.isqrt(k) + 1) if k < K + 400 else (1, math.isqrt(k) // 2, math.isqrt(k))
            for w in ws:
                need(w * w <= k and P(k) - P(k - w) <= 2 + tol, f"Lemma 8(c) eps={eps} k={k} w={w}")
        # Theorem 9 base: for k < K the bound is <= 0
        C = 2 * K + 4 * math.sqrt(K)
        need(all(2 * k + P(k) - C <= tol for k in range(K)), "Theorem 9 base")
    Q = lambda t: 4 * math.sqrt(t) - math.log(t)
    for k in range(18, 10 ** 6 + 1):
        w = math.isqrt(k)
        if not (Q(k) - Q(k - 1) <= 1 and Q(k) - Q(k - 2) <= 1 and Q(k) - Q(k - w) <= 2 + tol):
            raise Check(f"Remark 9.1 fails at k={k}")
    for k in range(18, 3000):                                # all w, not only the extreme one
        for w in range(1, math.isqrt(k) + 1):
            need(Q(k) - Q(k - w) <= 2 + tol, "Remark 9.1 (c)")
    need(all(2 * k + Q(k) <= 51 for k in range(1, 18)), "Remark 9.1 base")
    print("PART 2 ok: Lemma 8 (eps in {1, .5, .25, .1, .03}) and Remark 9.1 (k <= 10^6)")

# =============================================================================== PART 3: recursion vs constructions
def part3():
    LIM = 20000
    L = [0, 0, 1, 1]                                         # trivial lower bounds for c(0..3)
    for k in range(4, LIM + 1):
        best = min(L[k - 1] + 3, L[k - 2] + 5)
        for w in range(1, math.isqrt(k) + 1):
            best = min(best, L[k - w] + 2 * w + 2)
        L.append(best)
    U = [0, 0, 1]                                            # sizes of known 2-CNF encodings
    for k in range(3, LIM + 1):
        b = min(k * (k - 1) // 2, 3 * k - 6)
        p0 = math.isqrt(k)
        for p in range(max(2, p0 - 40), p0 + 41):
            q = -(-k // p)
            if q >= 2 and p < k and q < k:
                b = min(b, 2 * k + U[p] + U[q])
        U.append(b)
    for k in range(1, LIM + 1):
        need(L[k] <= U[k], f"recursion contradicts a construction at k={k}: L={L[k]} > U={U[k]}")
        need(L[k] >= 2 * k + 4 * math.sqrt(k) - math.log(k) - 51, f"closed form fails at k={k}")
    for k in range(3, 11):                                   # Kucera-Savicky-Vorel Thm 6.10: c(k) = 3k-6
        need(L[k] <= 3 * k - 6, "recursion contradicts c(k) = 3k-6")
    print("PART 3 ok: recursion lower bound L(k) <= known 2-CNF sizes U(k) for k <= 20000")
    print("     k |  L(k) |  U(k) | (L-2k)/sqrt k | (U-2k)/sqrt k")
    for k in (25, 100, 400, 2500, 10000, 20000):
        print(f" {k:5d} | {L[k]:5d} | {U[k]:5d} | {(L[k]-2*k)/math.sqrt(k):13.3f} | {(U[k]-2*k)/math.sqrt(k):13.3f}")

if __name__ == "__main__":
    try:
        part1()
        part2()
        part3()
    except Check as e:
        print("CHECK FAILED:", e)
        sys.exit(1)
    print("verify_alt.py: ALL CHECKS PASSED (answer = true)")
    sys.exit(0)
