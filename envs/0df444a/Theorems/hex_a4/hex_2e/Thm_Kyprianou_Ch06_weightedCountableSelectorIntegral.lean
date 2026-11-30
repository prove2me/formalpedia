-- Prove2me | Theorems.hex_a4.hex_2e.Thm_Kyprianou_Ch06_weightedCountableSelectorIntegral
-- name    : Kyprianou.Ch06.weightedCountableSelectorIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:51:37.686851+00:00
-- url     : https://prove2.me/theorems/a42ec6ce-2899-5410-8fa7-73b6742c6a7d
-- title:
--   Weighted countable selector integral
-- statement:
--   Integrate bounded measurable test functions against the weighted conditional laws of a countable selector.
-- source:
--   Kyprianou (2006), Exercise 6.9, solution pp. 334–336

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set Filter Function
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem weightedCountableSelectorIntegral {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (K : Omega → Nat) (hK : Measurable K)
    (Y : Omega → E) (hY : Measurable Y)
    (X : Nat → Omega → E) (hX : ∀ n, Measurable (X n))
    (R : Nat → Set Omega) (hR : ∀ n, MeasurableSet (R n))
    (c : Nat → ENNReal)
    (h : ∀ n A, MeasurableSet A →
      P {w | K w=n ∧ Y w∈A} = c n * P {w | X n w∈A ∧ w∈R n})
    (f : E → Complex) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ w, f (Y w) ∂P) =
      ∑' n, (↑(c n).toReal : Complex) * (∫ w in R n, f (X n w) ∂P) := by
  sorry
end Kyprianou.Ch06
