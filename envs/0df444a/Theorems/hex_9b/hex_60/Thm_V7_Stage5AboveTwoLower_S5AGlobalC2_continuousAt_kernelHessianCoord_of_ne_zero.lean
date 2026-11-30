-- Prove2me | Theorems.hex_9b.hex_60.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuousAt_kernelHessianCoord_of_ne_zero
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.continuousAt_kernelHessianCoord_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:49:17.378911+00:00
-- url     : https://prove2.me/theorems/9b60d4b2-6371-4d5e-badd-8f183f0317cb
-- title:
--   S5 AGlobal C2: continuous At kernel Hessian Coord of ne zero
-- statement:
--   The S5 AGlobal C2 construction uses the continuous At kernel Hessian Coord of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Continuity.lean#L57-L96
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Continuity.lean#L57-L96

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.continuousAt_kernelHessianCoord_of_ne_zero {r theta : ℝ}
    (hr : 2 < r) {d : ℕ} (x : Point d) (hx : x ≠ 0) (i : Fin d) :
    ContinuousAt (fun y ↦ kernelHessianCoord r theta y i) x := by sorry
