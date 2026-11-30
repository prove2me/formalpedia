-- Prove2me | Theorems.hex_d2.hex_6f.Thm_Kyprianou_Ch06_finiteCemeteryCylinderExtension
-- name    : Kyprianou.Ch06.finiteCemeteryCylinderExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:19:06.473658+00:00
-- url     : https://prove2.me/theorems/d26fb365-bc63-5ca7-8a36-9a5b26599c99
-- title:
--   Finite cemetery-cylinder extension
-- statement:
--   Extend equality for cylinders whose coordinate tests either omit a fixed cemetery point or are unrestricted, by induction on the number of remaining tests and finite measure subtraction.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Finset.Card
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteCemeteryCylinderExtension {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    [MeasurableSingletonClass E] (P : Measure Omega) [IsProbabilityMeasure P]
    (c : E) (m : Nat) (L R : Fin m → Omega → E)
    (hL : ∀ i, Measurable (L i)) (hR : ∀ i, Measurable (R i))
    (h : ∀ A : Fin m → Set E, (∀ i, MeasurableSet (A i)) →
      (∀ i, A i = univ ∨ c ∉ A i) →
      P {w | ∀ i, L i w ∈ A i} = P {w | ∀ i, R i w ∈ A i}) :
    ∀ A : Fin m → Set E, (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i, L i w ∈ A i} = P {w | ∀ i, R i w ∈ A i} := by
  sorry
end Kyprianou.Ch06
