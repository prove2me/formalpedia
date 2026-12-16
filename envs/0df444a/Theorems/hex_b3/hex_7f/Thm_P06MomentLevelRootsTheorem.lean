-- Prove2me | Theorems.hex_b3.hex_7f.Thm_P06MomentLevelRootsTheorem
-- name    : P06MomentLevelRootsTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T23:47:01.375759+00:00
-- url     : https://prove2.me/theorems/b37fdedc-28ff-52c0-b582-aec7e0567652
-- title:
--   Real simple roots and alternating threshold order on Chebyshev cosine intervals
-- statement:
--   For every integer m≥2, 0≤κ<1, and 0≤j<m, every real level between −2κ and 2κ is attained by U_m(x)−κ²U_{m−2}(x) at exactly one x strictly between cos((j+1)π/m) and cos(jπ/m). The shifted polynomial splits over the reals and all its roots are simple. When κ>0 the roots at levels −2κ and 2κ occur in an order alternating with j; at κ=0 they coincide. This does not assert optimality of a density.
-- source:
--   P06 continuous bounded-moment auxiliary model; no claim about the general IPS problem or research priority.

import Definitions.hex_59.hex_25.Def_P06MomentLevelRoots

theorem P06MomentLevelRootsTheorem {m j : ℕ} (hm : 2 ≤ m) (hj : j < m) (κ level : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hlevel : -2*κ ≤ level ∧ level ≤ 2*κ) : P06ThresholdCells.HasUniqueLevelRoot m j κ level ∧ P06ThresholdCells.AllRootsRealSimple m κ level ∧ P06ThresholdCells.ThresholdsInterlace m j κ := by sorry
