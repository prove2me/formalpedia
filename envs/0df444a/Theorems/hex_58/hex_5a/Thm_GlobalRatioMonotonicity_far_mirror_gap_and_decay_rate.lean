-- Prove2me | Theorems.hex_58.hex_5a.Thm_GlobalRatioMonotonicity_far_mirror_gap_and_decay_rate
-- name    : GlobalRatioMonotonicity.far_mirror_gap_and_decay_rate
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:27:00.704592+00:00
-- url     : https://prove2.me/theorems/585a3b4c-8729-53e7-b3ae-fcadf42dfd06
-- title:
--   Far mirror gap and decay rate: 25. Fixed-gap far-mirror rational geometry, decay rate, and assembled denominator-safe coefficient
-- statement:
--   25. Fixed-gap far-mirror rational geometry, decay rate, and assembled denominator-safe coefficient.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.far_mirror_gap_and_decay_rate` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L342-L357

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.far_mirror_gap_and_decay_rate :
    let p0 : Rat := 101 / 200
    let gap : Rat := 7 / 20
    let beta0 : Rat := 1000 / 9
    let d1Floor : Rat := 49 / 100
    let detCoeff : Rat := 4 * (160 * 120 + 480 * 40) / (d1Floor * d1Floor)
    let crossCoeff : Rat := 6 * 19200
    let denChgCoeff : Rat := 160 * 480
    let assembled : Rat :=
      4 * crossCoeff / (d1Floor * d1Floor * beta0 * beta0 * beta0 * beta0 * beta0) +
      detCoeff * denChgCoeff / (d1Floor * d1Floor)
    (p0 + gap) * (p0 + gap) < 1 - p0 * p0 ∧
    (12 : Rat) / beta0 < 4 * gap ∧
    assembled < 300000000000 := by sorry
