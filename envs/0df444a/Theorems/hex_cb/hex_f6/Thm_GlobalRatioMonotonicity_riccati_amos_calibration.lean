-- Prove2me | Theorems.hex_cb.hex_f6.Thm_GlobalRatioMonotonicity_riccati_amos_calibration
-- name    : GlobalRatioMonotonicity.riccati_amos_calibration
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:47:31.266438+00:00
-- url     : https://prove2.me/theorems/cbf6bcfa-1419-58bb-b4a6-42e0f6a23323
-- title:
--   Riccati amos calibration: 1. Exact algebraic Riccati-Amos calibration: U^2 + (2a/x)U - 1 = 0 implies 1/U - U = 2a/x
-- statement:
--   1. Exact algebraic Riccati-Amos calibration: U^2 + (2a/x)U - 1 = 0 implies 1/U - U = 2a/x
--       and the strict quadratic barrier denominator identity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.riccati_amos_calibration` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L48-L81

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.riccati_amos_calibration {U a x : Rat} (hU : U ≠ 0) (hx : x ≠ 0)
    (hquad : x * U * U + 2 * a * U - x = 0) :
    U⁻¹ - U = 2 * a / x := by sorry
