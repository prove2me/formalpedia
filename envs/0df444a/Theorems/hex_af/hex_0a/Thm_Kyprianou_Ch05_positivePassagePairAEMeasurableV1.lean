-- Prove2me | Theorems.hex_af.hex_0a.Thm_Kyprianou_Ch05_positivePassagePairAEMeasurableV1
-- name    : Kyprianou.Ch05.positivePassagePairAEMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:23.861444+00:00
-- url     : https://prove2.me/theorems/af0a2efd-a72d-4bf6-90b7-0cc8cf68ae77
-- title:
--   Almost-everywhere measurability of the passage pair on the full positive crossing event
-- statement:
--   Almost-everywhere measurability of the passage pair on the full positive crossing event
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.positivePassagePairAEMeasurableV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x)
    (hFull : ∀ᵐ w ∂P, PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageOvershoot Y death x w ∈ Ioi 0 ∧
      passageUndershoot Y Yleft death x w ∈ Ioc 0 x) :
    AEMeasurable (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P := by sorry
