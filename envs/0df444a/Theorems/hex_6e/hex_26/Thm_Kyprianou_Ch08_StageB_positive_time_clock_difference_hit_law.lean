-- Prove2me | Theorems.hex_6e.hex_26.Thm_Kyprianou_Ch08_StageB_positive_time_clock_difference_hit_law
-- name    : Kyprianou.Ch08.StageB.positive_time_clock_difference_hit_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:37:47.026943+00:00
-- url     : https://prove2.me/theorems/6e26d937-ca66-5c50-9ff9-bc7e5a0baf8f
-- title:
--   Raw clock law determines positive zero-visit probability
-- statement:
--   For two real Lévy clocks on a complete space, equality of their raw path laws implies equality of the probabilities that chronological time minus the clock visits zero at a strictly positive time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_e5.hex_0a.Thm_universalRawPathPositivePointCandidateV1
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_79.hex_f9.Thm_Kyprianou_Ch08_StageB_time_minus_levy_clock_is_levy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch03 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- A common raw Lévy clock law determines the probability that
the time-minus-clock process visits zero at a positive time. -/

theorem Kyprianou.Ch08.StageB.positive_time_clock_difference_hit_law {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X Y : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y P)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hLaw : P.map (fun w t => X t w) = P.map (fun w t => Y t w)) :
    P {w | hitNegative (fun t w => (t : ℝ) - X t w) 0 w ≠ ⊤} =
      P {w | hitNegative (fun t w => (t : ℝ) - Y t w) 0 w ≠ ⊤} := by sorry
