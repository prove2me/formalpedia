-- Prove2me | Theorems.hex_71.hex_c8.Thm_Kyprianou_Ch06_integratedNegativeTailLevyMeasure
-- name    : Kyprianou.Ch06.integratedNegativeTailLevyMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:31:07.907676+00:00
-- url     : https://prove2.me/theorems/71c834a1-a568-539f-9087-6eee1cb76e79
-- title:
--   Integrated negative tail defines a nonnegative ladder Lévy measure
-- statement:
--   Given finite negative tail at each positive level and integrability of its unit Laplace kernel, the positive tail-density measure has no zero atom, finite truncated first moment and the exact real Laplace exponent integral.
-- source:
--   Kyprianou (2006), Exercise 6.5, descending ladder height Lévy measure.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem integratedNegativeTailLevyMeasure (nu : Measure ℝ) (c : ℝ) (hc : 0 < c)
    (hfin : ∀ t : ℝ, 0 < t → nu (Iio (-t)) ≠ ⊤)
    (hInt : IntegrableOn (fun t : ℝ =>
      (1 - Real.exp (-t)) * (nu (Iio (-t))).toReal) (Ioi 0)) :
    ∃ m : Measure NNReal,
      (∀ A : Set NNReal, MeasurableSet A →
        m A = ENNReal.ofReal c *
          (∫⁻ y in A ∩ Ioi (0 : NNReal),
            nu (Iio (-(y : ℝ))) ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))))) ∧
      m {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y:ℝ)) ∂m) < ⊤ ∧
      ∀ q : ℝ, 0 ≤ q →
        (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-q*(y:ℝ))) ∂m).toReal =
          c * ∫ t in Ioi (0:ℝ), (1 - Real.exp (-q*t)) * (nu (Iio (-t))).toReal := by
  sorry
end Kyprianou.Ch06
