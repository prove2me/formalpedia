-- Prove2me | Theorems.hex_a4.hex_42.Thm_GlobalRatioMonotonicity_c3_halfline_rational_margins
-- name    : GlobalRatioMonotonicity.c3_halfline_rational_margins
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:29:19.454034+00:00
-- url     : https://prove2.me/theorems/a442fdc0-79a8-5137-b422-f8a7b2fb74b4
-- title:
--   C3 halfline rational margins: 31. Exact rational inner and exterior margins for c3(beta) > 0 on beta >= 125
-- statement:
--   31. Exact rational inner and exterior margins for c3(beta) > 0 on beta >= 125.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.c3_halfline_rational_margins` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L428-L432

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.c3_halfline_rational_margins :
    (3 / 8 : Rat) < (27 / 64 : Rat) * (97 / 100) - (4 / 125 : Rat) * ((51 / 50) * (51 / 50)) ∧
    948 * 125 * 5040 < 18 ^ 7 := by sorry
