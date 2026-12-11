-- Prove2me | Theorems.hex_6c.hex_25.Thm_GlobalRatioMonotonicity_rat_sq_nonneg
-- name    : GlobalRatioMonotonicity.rat_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:47:13.28855+00:00
-- url     : https://prove2.me/theorems/6c2582a2-4f68-5644-bc50-fa32e7c21fc1
-- title:
--   Rat sq nonneg (ARR-2026-3CEWH763KG84B8TM)
-- statement:
--   Formalized theorem `GlobalRatioMonotonicity.rat_sq_nonneg` from **Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization** (`ARR-2026-3CEWH763KG84B8TM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L30-L37

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by sorry
