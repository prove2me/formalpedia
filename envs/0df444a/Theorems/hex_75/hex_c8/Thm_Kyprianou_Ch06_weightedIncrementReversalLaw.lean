-- Prove2me | Theorems.hex_75.hex_c8.Thm_Kyprianou_Ch06_weightedIncrementReversalLaw
-- name    : Kyprianou.Ch06.weightedIncrementReversalLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:47:14.242235+00:00
-- url     : https://prove2.me/theorems/75c84f71-378c-5b41-bfd8-bf8532a1f99c
-- title:
--   Weighted finite increment reversal law
-- statement:
--   A weighted iid finite increment rectangle law is invariant under reversal for every measurable vector event.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii), solutions p. 335

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Data.Fin.Rev
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem weightedIncrementReversalLaw {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (A : Set Omega) (n : Nat) (W : Omega → Fin n → Real) (hW : Measurable W)
    (h : ∀ B : Fin n → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i, W w i ∈ B i}) = P A * ∏ i, mu (B i))
    (U : Set (Fin n → Real)) (hU : MeasurableSet U) :
    P (A ∩ W ⁻¹' U) = P (A ∩ {w | (fun i => W w i.rev) ∈ U}) := by
  sorry
end Kyprianou.Ch06
