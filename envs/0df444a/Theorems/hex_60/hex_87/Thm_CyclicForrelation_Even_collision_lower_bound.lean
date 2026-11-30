-- Prove2me | Theorems.hex_60.hex_87.Thm_CyclicForrelation_Even_collision_lower_bound
-- name    : CyclicForrelation.Even.collision_lower_bound
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T16:42:32.27585+00:00
-- url     : https://prove2.me/theorems/60877bf1-1e3e-5673-9324-05ad37c46f03
-- title:
--   Theorem 4 proof, Eq. (14) — collision bound $3(T/m)^m\ge N^{m-1}$ at any accuracy $\varepsilon<1$
-- statement:
--   Let $n\in\mathbb N$, $N=2^n$, $m\ge2$ and $0<\varepsilon<1$. Suppose a randomized nonadaptive algorithm makes at most $T$ oracle queries at every outcome of its private randomness and estimates the normalized cyclic trace $T_{2m}(f)$ to additive error $\varepsilon$ with probability at least $2/3$ on every tuple of sign functions $f$. Then
--   $$N^{m-1}\ \le\ 3\Big(\frac Tm\Big)^m,$$
--   equivalently $T\ge m\,3^{-1/m}N^{1-1/m}$, which is Eq. (14).
--
--   This is the constant-accuracy part of the proof of Theorem 4. On Construction 2 one has $T_{2m}=\sigma$ (Proposition 3), so an $\varepsilon$-estimator with $\varepsilon<1$ recovers the hidden sign $\sigma$. Unless the $m$-way collision event $C$ occurs, the answers carry no information about $\sigma$, and $\Pr[C]\le (T/m)^m/N^{m-1}$ by Eq. (13), so $2/3\le\tfrac12+\tfrac12(T/m)^m/N^{m-1}$.
--
--   **Formalization Note** The conclusion is the polynomial form of Eq. (14) (the inequality before taking $m$-th roots); the algorithm is any element of the private-seed nonadaptive query-list model with total cost at most $q$.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 2.1, proof of Theorem 4, pp. 11–13: Eqs. (13)–(14) on pp. 11–12 (case B ≡ σ).

import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

namespace CyclicForrelation.Even

/-- Eq. (14), before taking m-th roots: any nonadaptive algorithm of cost q that estimates
T_{2m} to accuracy ε < 1 with success 2/3 satisfies N^(m-1) ≤ 3 (q/m)^m. -/
theorem collision_lower_bound (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (q : ℕ) (hq : Achievable n (2 * m) ε (2 / 3) q) :
    (cubeSize n : ℝ) ^ (m - 1) ≤ 3 * ((q : ℝ) / m) ^ m := by sorry

end CyclicForrelation.Even
