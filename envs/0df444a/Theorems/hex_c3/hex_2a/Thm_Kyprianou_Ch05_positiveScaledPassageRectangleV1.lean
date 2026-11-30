-- Prove2me | Theorems.hex_c3.hex_2a.Thm_Kyprianou_Ch05_positiveScaledPassageRectangleV1
-- name    : Kyprianou.Ch05.positiveScaledPassageRectangleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:25:39.526107+00:00
-- url     : https://prove2.me/theorems/c32a9049-238f-4a85-8b92-65de7b531a1e
-- title:
--   Scaled passage rectangle law on the conull positive passage event
-- statement:
--   Scaled passage rectangle law on the conull positive passage event
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.positiveScaledPassageRectangleV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (x : Real) (hx : 0 < x)
    (hFull : ∀ᵐ w ∂P, PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageOvershoot Y death x w ∈ Ioi 0 ∧
      passageUndershoot Y Yleft death x w ∈ Ioc 0 x)
    (hm : AEMeasurable (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P)
    (A B : Set Real) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measure.map (fun w : Omega =>
      (passageOvershoot Y death x w / x, passageUndershoot Y Yleft death x w / x)) P
      (A ×ˢ B) =
    positiveJointPassageLaw P Y Yleft death x
      ((fun u : Real => u/x) ⁻¹' (A ∩ Ioi 0))
      ((fun y : Real => y/x) ⁻¹' (B ∩ Ioc 0 1)) := by sorry
