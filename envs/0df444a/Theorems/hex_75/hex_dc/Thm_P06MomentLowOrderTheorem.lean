-- Prove2me | Theorems.hex_75.hex_dc.Thm_P06MomentLowOrderTheorem
-- name    : P06MomentLowOrderTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-17T02:05:24.343615+00:00
-- url     : https://prove2.me/theorems/75dcd66d-90f0-5ce5-bcad-e40e087bdf9e
-- title:
--   Exact first and second moment extrema for every mass budget
-- statement:
--   For every mass budget T in [0,2], the first absolute moment is at most T−T²/4 under the zeroth-moment constraint, and the second absolute moment is at most T/2−T²/8 under the zeroth- and first-moment constraints. Both upper bounds are attained by densities of exact absolute mass T on [-1,1], under the pointwise bound |f| ≤ 1.
--
--   The [all-order, at-most-budget optimum](p2m:theorem/71810715-6ec3-542c-8417-edc4ad7c3323) was published earlier. This low-order statement additionally makes exact-budget attainment explicit for orders one and two.
-- source:
--   P06 continuous bounded-moment auxiliary model; no claim about the general IPS problem or research priority.

import Definitions.hex_b8.hex_fc.Def_P06MomentLowOrder

theorem P06MomentLowOrderTheorem : ∀ T : ℝ, 0 ≤ T → T ≤ 2 → P06LowMoments.Sharp 1 T (T-T^2/4) ∧ P06LowMoments.Sharp 2 T (T/2-T^2/8) := by sorry
