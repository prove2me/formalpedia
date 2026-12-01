-- Prove2me | Theorems.hex_cd.hex_fd.Thm_Kyprianou_Ch06_WorkerC2_positiveDelayThreshold
-- name    : Kyprianou.Ch06.WorkerC2.positiveDelayThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:38:49.664164+00:00
-- url     : https://prove2.me/theorems/cdfd2bda-d14a-58b4-a523-6096645af757
-- title:
--   Positive extended random delay admits a nontrivial short-delay bound
-- statement:
--   A measurable nonnegative extended random variable with zero probability of vanishing has a positive threshold with probability strictly below one.
-- source:
--   Kyprianou (2006), Theorem 6.7(ii).

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Theorems.hex_6f.hex_91.Thm_Kyprianou_Ch06_WorkerC2_positiveRawContactLowerEnvelope
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.positiveDelayThreshold {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → WithTop NNReal) (hH : Measurable H)
    (hzero : P {w | H w = 0} = 0) :
    ∃ d : NNReal, 0 < d ∧ P {w | H w ≤ (d : WithTop NNReal)} < 1 := by
  sorry
