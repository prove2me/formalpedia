-- Prove2me | Theorems.hex_b3.hex_11.Thm_Kyprianou_Ch06_finiteIntensityCompoundPoissonSupportedCharacterLaw
-- name    : Kyprianou.Ch06.finiteIntensityCompoundPoissonSupportedCharacterLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:40:13.843377+00:00
-- url     : https://prove2.me/theorems/b31160c1-4c8e-537e-89b3-795caa16b4e2
-- title:
--   Supported compound Poisson character law
-- statement:
--   The compound Poisson law of a finite intensity concentrated in a measurable additively closed set containing zero has the same support and the usual character transform.
-- source:
--   Kyprianou (2006), Exercise 6.9(iii)-(iv), solution pp. 335–336

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory
open scoped BigOperators ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteIntensityCompoundPoissonSupportedCharacterLaw {E : Type} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] (Λ : Measure E) [IsFiniteMeasure Λ]
    (H : Set E) (hH : MeasurableSet H) (hzero : (0 : E) ∈ H)
    (haddH : ∀ x y, x ∈ H → y ∈ H → x+y ∈ H)
    (hΛH : ∀ᵐ x ∂Λ, x ∈ H) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ H) ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x * f y) →
        (∫ x, f x ∂ν) = Complex.exp (∫ x, (f x - 1) ∂Λ) := by
  sorry
end Kyprianou.Ch06
