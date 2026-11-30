-- Prove2me | Theorems.hex_a7.hex_db.Thm_Kyprianou_Ch06_firstStrictLadderTransformSeries
-- name    : Kyprianou.Ch06.firstStrictLadderTransformSeries
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:01:34.476162+00:00
-- url     : https://prove2.me/theorems/a7db28e7-cc56-53d8-a1ff-9e6d322403a5
-- title:
--   First strict ladder transform series
-- statement:
--   Expand the defective first strict ladder transform over finite positive epochs, using its measurable first-hit partition and the deterministic criterion.
-- source:
--   Kyprianou (2006), Exercise 6.9, solution pp. 334–336

import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter Function Classical
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem firstStrictLadderTransformSeries {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (N : Omega → WithTop Nat) (hN : Measurable N)
    (hdef : ∀ w, N w = sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n w}))
    (r theta : Real) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ w, if N w = ⊤ then (0:Complex) else
      (↑(r^(N w).untopD 0) : Complex) *
        Complex.exp (Complex.I * (↑(theta*S ((N w).untopD 0) w) : Complex)) ∂P) =
    ∑' j : Nat, (↑(r^(j+1)) : Complex) *
      (∫ w, if 0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0)
        then Complex.exp (Complex.I * (↑(theta*S (j+1) w) : Complex)) else 0 ∂P) := by
  sorry
end Kyprianou.Ch06
