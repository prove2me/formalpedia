-- Prove2me | Theorems.hex_c7.hex_b6.Thm_GlobalRatioMonotonicity_r0_centering_determinant_invariant
-- name    : GlobalRatioMonotonicity.r0_centering_determinant_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:25:45.332295+00:00
-- url     : https://prove2.me/theorems/c7b63495-0839-5f2b-8356-3c2c7efab3f3
-- title:
--   R0 centering determinant invariant: 21. Exact invariance of the covariance determinant under r0-centering
-- statement:
--   21. Exact invariance of the covariance determinant under r0-centering.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.r0_centering_determinant_invariant` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L271-L274

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.r0_centering_determinant_invariant (kd kf hdd hdf r0 : Rat) :
    kd * (hdf - r0 * kf) - kf * (hdd - r0 * kd) = kd * hdf - kf * hdd := by sorry
