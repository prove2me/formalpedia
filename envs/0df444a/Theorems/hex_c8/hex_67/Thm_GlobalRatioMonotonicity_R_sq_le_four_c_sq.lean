-- Prove2me | Theorems.hex_c8.hex_67.Thm_GlobalRatioMonotonicity_R_sq_le_four_c_sq
-- name    : GlobalRatioMonotonicity.R_sq_le_four_c_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:07:53.728164+00:00
-- url     : https://prove2.me/theorems/c867db0b-9d92-5225-9bd9-9e7976383e81
-- title:
--   R sq le four c sq: 10. Global upper bound R^2 <= 4 c^2 on [0,1]^2 for c^2 >= 1/2
-- statement:
--   10. Global upper bound R^2 <= 4 c^2 on [0,1]^2 for c^2 >= 1/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.R_sq_le_four_c_sq` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L159-L171

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.R_sq_le_four_c_sq {c2 P Q : Rat}
    (hc2 : 1 / 2 ≤ c2) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    4 * (c2 * (1 - P - Q) + P * Q) ≤ 4 * c2 := by sorry
