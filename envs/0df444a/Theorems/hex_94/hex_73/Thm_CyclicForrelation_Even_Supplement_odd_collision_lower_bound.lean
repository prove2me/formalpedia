-- Prove2me | Theorems.hex_94.hex_73.Thm_CyclicForrelation_Even_Supplement_odd_collision_lower_bound
-- name    : CyclicForrelation.Even.Supplement.odd_collision_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:50.382075+00:00
-- url     : https://prove2.me/theorems/9473fb53-efcb-50f2-8559-cccf2a8c23f2
-- title:
--   Eq. (24): $N^{m-1}\le3(q/m)^m$ for odd cycles
-- statement:
--   Let $m\ge2$ and $0<\varepsilon<1/2$. If a nonadaptive randomized algorithm with total cost at most $q$ estimates the cyclic trace $T_{2m+1}$ to additive error $\varepsilon$ with success probability at least $2/3$ on every input, then
--   $$N^{m-1}\le3\Big(\frac qm\Big)^m .$$
--
--   Taking $m$-th roots gives Eq. (24), $q\ge m3^{-1/m}N^{1-1/m}$.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 16, Eq. (24).

import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity
import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- Eq. (24), before taking m-th roots: any nonadaptive algorithm of cost q estimating T_{2m+1}
to accuracy ε < 1/2 with success 2/3 satisfies N^(m-1) ≤ 3 (q/m)^m. -/
theorem odd_collision_lower_bound (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (q : ℕ) (hq : Achievable n (2 * m + 1) ε (2 / 3) q) :
    (cubeSize n : ℝ) ^ (m - 1) ≤ 3 * ((q : ℝ) / m) ^ m := by sorry

end CyclicForrelation.Even.Supplement
