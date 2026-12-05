-- Prove2me | Theorems.hex_86.hex_57.Thm_Kyprianou_Ch08_StageB_fixed_largest_root_strict_upcrossing_probability
-- name    : Kyprianou.Ch08.StageB.fixed_largest_root_strict_upcrossing_probability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:14:08.010933+00:00
-- url     : https://prove2.me/theorems/8657dac1-4336-5332-877c-9f50c10ea4ba
-- title:
--   Fixed-largest-root strict upcrossing probability
-- statement:
--   The probability of strictly crossing a positive level is the exponential of minus that level times the largest positive zero of the Laplace exponent.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_51.hex_cf.Thm_Kyprianou_Ch04_exercise46FixedStrictRootTransformV1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch03

/-- The Chapter 4 fixed-largest-root upcrossing transform, converted
into the actual event probability for crossing a strictly positive level. -/

theorem Kyprianou.Ch08.StageB.fixed_largest_root_strict_upcrossing_probability {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (A : SpectrallyNegativeLevy P F)
    (hNot : ¬ (∀ᵐ w ∂P, Antitone (fun t => A.X t w)))
    (c : ℝ) (hc : 0 < c) (hRoot : A.ψ c = 0)
    (hMax : ∀ β : ℝ, 0 ≤ β → A.ψ β = 0 → β ≤ c) :
    ∀ a : ℝ, 0 < a →
      P {w | ∃ t : ℝ≥0, 0 < t ∧ a < A.X t w} = ENNReal.ofReal (Real.exp (-c * a)) := by sorry
