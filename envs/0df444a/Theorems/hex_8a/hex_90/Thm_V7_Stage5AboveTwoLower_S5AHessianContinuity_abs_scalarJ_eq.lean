-- Prove2me | Theorems.hex_8a.hex_90.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_abs_scalarJ_eq
-- name    : V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_scalarJ_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:48:42.284505+00:00
-- url     : https://prove2.me/theorems/8a903cbf-bcff-44ed-a93d-cb875527ddb5
-- title:
--   S5 AHessian Continuity: abs scalar J eq
-- statement:
--   The S5 AHessian Continuity construction uses the abs scalar J eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L29-L31
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L29-L31

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair

theorem V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_scalarJ_eq {r a : ℝ} (hr : 1 < r) :
    |O3.Experimental.scalarJ r a| = |a| ^ (r - 1) := by sorry
