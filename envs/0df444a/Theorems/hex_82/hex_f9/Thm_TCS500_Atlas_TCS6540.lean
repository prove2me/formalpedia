-- Prove2me | Theorems.hex_82.hex_f9.Thm_TCS500_Atlas_TCS6540
-- name    : TCS500.Atlas.TCS6540
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:04.979489+00:00
-- url     : https://prove2.me/theorems/82f95652-5e76-5592-88ae-89afdfc15392
-- title:
--   Superlogarithmic static cell-probe lower bounds (TCS-6540)
-- statement:
--   Does there exist a fixed integer $k\ge 2$ and a uniformly polynomial-time computable family of Boolean functions $F_{n}$ on an n-word database and a $k\lceil \log _{2} n\rceil$-bit query such that its optimal deterministic static cell-probe query complexity $t_F^\star(n)$, with word size $\lceil 4\log _{2} n\rceil$ bits and $n\lceil \log _{2} n\rceil ^{2}$ memory cells, satisfies $t_F^\star(n)/\log _{2} n\to \infty$ as $n\to \infty$?
--
--   For each integer $n\ge 2$ put $w=\lceil 4\log _{2} n\rceil$ and $s=n\lceil \log _{2} n\rceil ^{2}$. A database is $D\in (\{0,1\}^{w})^{n}$, a query is $q\in \{0,1\}^{k\lceil \log _{2} n\rceil}$, and $F_{n}(D,q)\in \{0,1\}$. Explicit means that a single deterministic Turing machine computes $F_{n}(D,q)$, given $(1^{n},D,q)$, in time polynomial in n; no advice is allowed in this definition. A data structure may preprocess D by any map $E_{n}$ into s cells of w bits each. Preprocessing time is unrestricted, and this encoding may be nonlinear and nonuniform. For each query, a deterministic adaptive decision tree reads cells, choosing the next address from the query and previously read contents, and must output $F_{n}(D,q)$ exactly for every database. Computation between probes is free. The trees may depend on n, F and the query, but their only access to D is through $E_{n}(D)$. Each query starts without free database-dependent private information; memory is static and read-only. Define $t_F^\star(n)$ as the minimum, over all such encodings and trees, of the maximum number of probes over all D and q. All memory cells count toward s. This card fixes a near-linear-space, short-query, one-bit-answer specialization of the broader static lower-bound challenge; it does not assert equivalence to every space or word-size variant.
--
--   Prove that some fixed k and admissible uniform family F satisfy: for every real $B>0$ there is N such that $t_F^\star(n)>B \log _{2} n$ for every $n\ge N$. Alternatively, prove the exact negation: for every fixed k and every admissible family F, there is a finite $B>0$ such that $t_F^\star(n)\le B \log _{2} n$ for arbitrarily large n. In particular, the negative answer need not establish an $O(\log  n)$ bound for all sufficiently large n.
-- source:
--   TCS-6540, Superlogarithmic static cell-probe lower bounds, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6540. Michal Koucký; Bruno Loff; Tulasimohan Molli; Michael E. Saks The Natural Proofs Barrier against Data-Structure Lower-Bounds, STOC 2026, pp. 1338–1343; full author manuscript dated 27 December 2025, Open Problem 1.1, §§1.2–1.3 and 2.3; front-matter errata qualify coverage and the older rigidity discussion https://doi.org/10.1145/3798129.3800843. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Probes.lean (TCS500.Full.D.staticHard).

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs

theorem TCS500.Atlas.TCS6540 :
    TCS500.Full.D.staticHard := by sorry
