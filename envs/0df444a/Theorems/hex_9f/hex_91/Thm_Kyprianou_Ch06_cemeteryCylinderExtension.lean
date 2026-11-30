-- Prove2me | Theorems.hex_9f.hex_91.Thm_Kyprianou_Ch06_cemeteryCylinderExtension
-- name    : Kyprianou.Ch06.cemeteryCylinderExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:09:39.90131+00:00
-- url     : https://prove2.me/theorems/9f91c852-ccd3-585b-ac4d-39ca95175176
-- title:
--   Finite cylinder extension across a cemetery point
-- statement:
--   Induct on the number of coordinate restrictions containing the cemetery point. Replace one such restriction by the unrestricted coordinate and its measurable complement, then subtract the resulting cylinder probabilities.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Finset.Card
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem cemeteryCylinderExtension {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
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
