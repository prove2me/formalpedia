-- Prove2me | Theorems.hex_76.hex_ab.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_abs_lpPowerFDeriv_apply_le
-- name    : V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_lpPowerFDeriv_apply_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:47:51.198173+00:00
-- url     : https://prove2.me/theorems/76abafc8-aa71-55f6-a11a-c6e4d8174ca5
-- title:
--   S5 AHessian Continuity: abs lp Power FDeriv apply le
-- statement:
--   The S5 AHessian Continuity construction uses the abs lp Power FDeriv apply le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L33-L54
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L33-L54

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair

theorem V7.Stage5AboveTwoLower.S5AHessianContinuity.abs_lpPowerFDeriv_apply_le {r : ℝ} (hr : 2 < r) {d : ℕ}
    (x h : Point d) :
    |lpPowerFDeriv r x h| ≤
      r * O3.lpNorm r x ^ (r - 1) * lpAmbientConstant r d * ‖h‖ := by sorry
