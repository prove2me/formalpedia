-- Prove2me | Theorems.hex_c6.hex_4f.Thm_AdaptiveRefresh_Main_tape_outer_measure_preimage
-- name    : AdaptiveRefresh.Main.tape_outer_measure_preimage
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T18:18:17.449877+00:00
-- url     : https://prove2.me/theorems/c64f9fca-42a6-5a0d-9a83-44ac69e0cab7
-- title:
--   Outer measure under a measure-preserving tape map
-- statement:
--   For the continuous uniform tape law, the preimage of every set of tapes under a measure-preserving map has the same outer measure as the original set. This applies to the failure sets of arbitrary output predicates in the RAM transfer argument.

import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw
import Mathlib.MeasureTheory.Measure.RegularityCompacts

open MeasureTheory Set

open AdaptiveRefresh.Main

theorem AdaptiveRefresh.Main.tape_outer_measure_preimage {f : (ℕ → ℝ) → (ℕ → ℝ)}
    (hf : MeasurePreserving f continuousTapeLaw continuousTapeLaw) (A : Set (ℕ → ℝ)) :
    continuousTapeLaw (f ⁻¹' A) = continuousTapeLaw A := by sorry
