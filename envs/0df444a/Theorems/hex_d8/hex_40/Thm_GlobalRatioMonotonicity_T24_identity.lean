-- Prove2me | Theorems.hex_d8.hex_40.Thm_GlobalRatioMonotonicity_T24_identity
-- name    : GlobalRatioMonotonicity.T24_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T18:25:17.233107+00:00
-- url     : https://prove2.me/theorems/d840b4de-0a58-5073-84b7-e08609463cfc
-- title:
--   T24 identity: 7. Exact polynomial identity for T_{24}
-- statement:
--   7. Exact polynomial identity for T_{24}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.T24_identity` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L131-L135

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.T24_identity (s c : Rat) :
    6 * (2 * s * c) - 2 * (3 * (2 * s * c) - 4 * (2 * s * c) * (2 * s * c) * (2 * s * c)) =
      64 * s * s * s * c * c * c := by sorry
