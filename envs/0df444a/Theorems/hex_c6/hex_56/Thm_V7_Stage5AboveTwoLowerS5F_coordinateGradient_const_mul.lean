-- Prove2me | Theorems.hex_c6.hex_56.Thm_V7_Stage5AboveTwoLowerS5F_coordinateGradient_const_mul
-- name    : V7.Stage5AboveTwoLowerS5F.coordinateGradient_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:40:41.620607+00:00
-- url     : https://prove2.me/theorems/c6560d3f-6dcb-44e3-bbf8-010293dec5cd
-- title:
--   Stage5 Above Two Lower S5 F: coordinate Gradient const mul
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the coordinate Gradient const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/ObjectiveData.lean#L98-L108
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/ObjectiveData.lean#L98-L108

import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.coordinateGradient_const_mul (f : Point d → ℝ) (g : Point d → Point d)
    (c : ℝ) (hgrad : O3.IsCoordinateGradient f g) :
    O3.IsCoordinateGradient (fun x => c * f x) (fun x => c • g x) := by sorry
