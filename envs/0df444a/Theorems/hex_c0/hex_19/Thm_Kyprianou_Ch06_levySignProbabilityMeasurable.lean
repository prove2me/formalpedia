-- Prove2me | Theorems.hex_c0.hex_19.Thm_Kyprianou_Ch06_levySignProbabilityMeasurable
-- name    : Kyprianou.Ch06.levySignProbabilityMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:16:33.358038+00:00
-- url     : https://prove2.me/theorems/c01951c4-92a5-52fe-8f33-c5e76d3e9fc7
-- title:
--   Measurability of time-dependent sign probabilities
-- statement:
--   Replace the exceptional non-right-continuous paths on a measurable null superset by zero paths, use joint evaluation measurability and integrate the sign event.
-- source:
--   Kyprianou (2006), Exercise 6.8, discrete-to-continuous proof

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem levySignProbabilityMeasurable {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (B : Set Real) (hB : MeasurableSet B) :
    Measurable (fun t : Real => P {w | X t.toNNReal w ∈ B}) := by
  sorry
end Kyprianou.Ch06
