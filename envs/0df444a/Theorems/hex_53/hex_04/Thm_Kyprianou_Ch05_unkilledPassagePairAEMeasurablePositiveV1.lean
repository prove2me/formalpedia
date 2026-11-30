-- Prove2me | Theorems.hex_53.hex_04.Thm_Kyprianou_Ch05_unkilledPassagePairAEMeasurablePositiveV1
-- name    : Kyprianou.Ch05.unkilledPassagePairAEMeasurablePositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:14.77002+00:00
-- url     : https://prove2.me/theorems/5304b3d6-d3b4-545e-8b34-a204d5192ccc
-- title:
--   Positive-level overshoot and undershoot pair is almost surely measurable
-- statement:
--   Positive-level overshoot and undershoot pair is almost surely measurable
-- source:
--   Kyprianou (2006), Theorem 5.7.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPassagePairAEMeasurablePositiveV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (x : Real) (hx : 0 < x) :
    AEMeasurable (fun w => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) P := by sorry
