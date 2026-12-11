-- Prove2me | Theorems.hex_6c.hex_aa.Thm_GlobalRatioMonotonicity_small_beta_closure_bound
-- name    : GlobalRatioMonotonicity.small_beta_closure_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:31:01.465599+00:00
-- url     : https://prove2.me/theorems/6caa4639-f766-5638-96da-be4d194b5866
-- title:
--   Small beta closure bound: 8. Exact small-beta closing inequality for 0 < beta <= 1/20 (k = beta/2 <= 1/40)
-- statement:
--   8. Exact small-beta closing inequality for 0 < beta <= 1/20 (k = beta/2 <= 1/40).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.small_beta_closure_bound` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L137-L150

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.small_beta_closure_bound {k : Rat} (hk0 : 0 < k) (hk : k ≤ 1 / 40) :
    0 < (1 - (1 : Rat) / 1000000) - (71 / 100 : Rat) * (k * k * k * k) := by sorry
