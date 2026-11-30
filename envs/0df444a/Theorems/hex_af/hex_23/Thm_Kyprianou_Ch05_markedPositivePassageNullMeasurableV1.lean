-- Prove2me | Theorems.hex_af.hex_23.Thm_Kyprianou_Ch05_markedPositivePassageNullMeasurableV1
-- name    : Kyprianou.Ch05.markedPositivePassageNullMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:31.441835+00:00
-- url     : https://prove2.me/theorems/af233085-0459-41b2-8010-db305f611db0
-- title:
--   Null measurability of the marked positive passage event
-- statement:
--   Null measurability of the marked positive passage event
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.markedPositivePassageNullMeasurableV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) (A B : Set Real)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAp : A ⊆ Ioi 0) (hBp : B ⊆ Icc 0 x) :
    NullMeasurableSet {w : Omega | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageOvershoot Y death x w ∈ A ∧
      passageUndershoot Y Yleft death x w ∈ B} P := by sorry
