-- Prove2me | Theorems.hex_6b.hex_a2.Thm_GlobalRatioMonotonicity_phi_min_exact
-- name    : GlobalRatioMonotonicity.phi_min_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:31:10.91022+00:00
-- url     : https://prove2.me/theorems/6ba22198-559b-5e8d-8667-cebac4c404a2
-- title:
--   Phi min exact: 13. Exact global lower bound min_{u in [0,1]} (2u^2 - u - 1) = -9/8
-- statement:
--   13. Exact global lower bound min_{u in [0,1]} (2u^2 - u - 1) = -9/8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.phi_min_exact` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L197-L200

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.phi_min_exact (u : Rat) : -9 / 8 ≤ 2 * u * u - u - 1 := by sorry
