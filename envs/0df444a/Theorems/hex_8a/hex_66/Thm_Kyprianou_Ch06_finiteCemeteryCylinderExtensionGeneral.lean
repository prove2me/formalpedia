-- Prove2me | Theorems.hex_8a.hex_66.Thm_Kyprianou_Ch06_finiteCemeteryCylinderExtensionGeneral
-- name    : Kyprianou.Ch06.finiteCemeteryCylinderExtensionGeneral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:44:49.659285+00:00
-- url     : https://prove2.me/theorems/8a668f8d-86d3-5036-ad56-abb64106606e
-- title:
--   Finite cemetery-cylinder extension without singleton measurability
-- statement:
--   Equality on finite cylinder tests excluding a distinguished point or imposing no restriction extends to every measurable cylinder by finite measure subtraction; no singleton measurability is required.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Finset.Card
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteCemeteryCylinderExtensionGeneral {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (c : E) (m : Nat) (L R : Fin m → Omega → E)
    (hL : ∀ i, Measurable (L i)) (hR : ∀ i, Measurable (R i))
    (h : ∀ A : Fin m → Set E, (∀ i, MeasurableSet (A i)) →
      (∀ i, A i = univ ∨ c ∉ A i) →
      P {w | ∀ i, L i w ∈ A i} = P {w | ∀ i, R i w ∈ A i}) :
    ∀ A : Fin m → Set E, (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i, L i w ∈ A i} = P {w | ∀ i, R i w ∈ A i} := by
  sorry
end Kyprianou.Ch06
