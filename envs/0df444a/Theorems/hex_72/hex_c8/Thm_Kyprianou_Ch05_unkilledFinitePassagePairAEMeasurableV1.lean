-- Prove2me | Theorems.hex_72.hex_c8.Thm_Kyprianou_Ch05_unkilledFinitePassagePairAEMeasurableV1
-- name    : Kyprianou.Ch05.unkilledFinitePassagePairAEMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:57:22.770026+00:00
-- url     : https://prove2.me/theorems/72c8e7a7-2c8d-5d5e-a507-ccd3d7b9aee8
-- title:
--   Almost sure finite passage gives measurable scaled coordinates
-- statement:
--   Almost sure finite passage gives measurable scaled coordinates
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.unkilledFinitePassagePairAEMeasurableV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x)
    (hFinite : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    AEMeasurable (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P := by sorry
