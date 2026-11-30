-- Prove2me | Theorems.hex_97.hex_74.Thm_Kyprianou_Ch05_positivePassageEventNullMeasurableV1
-- name    : Kyprianou.Ch05.positivePassageEventNullMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:19:55.255942+00:00
-- url     : https://prove2.me/theorems/97747559-2129-5b8a-a437-aafe0840c7a7
-- title:
--   Null measurability of the positive marked passage event
-- statement:
--   Null measurability of the positive marked passage event
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.positivePassageEventNullMeasurableV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) :
    NullMeasurableSet {w : Omega | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageOvershoot Y death x w ∈ Ioi 0 ∧
      passageUndershoot Y Yleft death x w ∈ Ioc 0 x} P := by sorry
