-- Prove2me | Theorems.hex_4c.hex_1d.Thm_Kyprianou_Ch06_weightedWalkPrefixCharacteristicFunction
-- name    : Kyprianou.Ch06.weightedWalkPrefixCharacteristicFunction
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:07:33.34767+00:00
-- url     : https://prove2.me/theorems/4c1d78e2-6fb1-5555-81f4-d0945793ace9
-- title:
--   Weighted walk prefix characteristic function
-- statement:
--   The finite weighted increment rectangle law gives the product characteristic function of the walk on the weighting event, by equality of finite-product measures and telescoping.
-- source:
--   Kyprianou (2006), Exercise 6.9(i), solutions p. 334

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem weightedWalkPrefixCharacteristicFunction {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hzero : ∀ᵐ w ∂P, S 0 w = 0)
    (A : Set Omega) (hA : MeasurableSet A) (k : Nat)
    (h : ∀ B : Fin k → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i : Fin k, S (i.val+1) w - S i.val w ∈ B i}) =
        P A * ∏ i : Fin k, P {w | S 1 w ∈ B i}) :
    ∀ theta : Real,
      (∫ w in A, Complex.exp (Complex.I * (↑(theta * S k w) : Complex)) ∂P) =
        ((P A).toReal : Complex) *
          (∫ w, Complex.exp (Complex.I * (↑(theta * S 1 w) : Complex)) ∂P)^k := by
  sorry
end Kyprianou.Ch06
