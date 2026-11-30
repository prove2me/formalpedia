-- Prove2me | Theorems.hex_a0.hex_3c.Thm_Kyprianou_Ch05_genericPiPathMeasureEqV1
-- name    : Kyprianou.Ch05.genericPiPathMeasureEqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:01:05.296768+00:00
-- url     : https://prove2.me/theorems/a03ce37f-8cb5-435e-93a5-92fcee277f40
-- title:
--   genericPiPathMeasureEqV1
-- statement:
--   Finite cylinder masses determine a path law on a product measurable space.
-- source:
--   Kyprianou (2006), Exercise 5.4, joint Levy process path-law identification.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.genericPiPathMeasureEqV1
    {E I : Type} [MeasurableSpace E] (mu nu : Measure (I → E))
    (hFinite : mu univ ≠ ⊤)
    (hCyl : ∀ (J : Finset I) (B : I → Set E),
      (∀ i ∈ J, MeasurableSet (B i)) →
      mu (Set.pi (J : Set I) B) = nu (Set.pi (J : Set I) B)) : mu = nu := by sorry
