-- Prove2me | Theorems.hex_48.hex_d6.Thm_Kyprianou_Ch06_Bridges_signedCharacteristicRootsClosedUnderWeakLimitsV2
-- name    : Kyprianou.Ch06.Bridges.signedCharacteristicRootsClosedUnderWeakLimitsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:56:38.840931+00:00
-- url     : https://prove2.me/theorems/48d60631-cca9-5814-9a7c-94786068c4ae
-- title:
--   Signed joint characteristic convolution roots survive weak limits
-- statement:
--   For a weakly convergent sequence of probability measures on nonnegative time and a fixed spatial half-line, existence of a joint characteristic convolution root of a fixed positive integer order for each measure implies existence of such a root for the limit.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.signedCharacteristicRootsClosedUnderWeakLimitsV2 (positive : Bool) (m : Nat) (hm : 0 < m)
    (mu : Nat → ProbabilityMeasure (NNReal × Real)) (nu : ProbabilityMeasure (NNReal × Real))
    (hlim : Tendsto mu atTop (𝓝 nu))
    (hs : ∀ n, ∀ᵐ z ∂(mu n : Measure (NNReal × Real)), if positive then 0 ≤ z.2 else z.2 ≤ 0)
    (hr : ∀ n, ∃ p : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(mu n : Measure (NNReal × Real))) =
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(p : Measure (NNReal × Real)))^m) :
    ∃ p : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real))) =
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(p : Measure (NNReal × Real)))^m := by
  sorry
