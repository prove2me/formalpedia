-- Prove2me | Theorems.hex_87.hex_a0.Thm_Kyprianou_Ch05_unkilledPassageTestCentrePositiveV1
-- name    : Kyprianou.Ch05.unkilledPassageTestCentrePositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:15.973912+00:00
-- url     : https://prove2.me/theorems/87a01326-3f84-42ea-84c8-101bff8bdc18
-- title:
--   Centre a bounded continuous passage test at a positive barrier
-- statement:
--   Centre a bounded continuous passage test at a positive barrier
-- source:
--   Kyprianou (2006), Theorem 5.7.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPassageTestCentrePositiveV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (x : Real) (hx : 0 < x)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) (c : Real) :
    passageTestExpectation P Y Yleft death x (fun p => f p-c) =
      passageTestExpectation P Y Yleft death x f - c := by sorry
