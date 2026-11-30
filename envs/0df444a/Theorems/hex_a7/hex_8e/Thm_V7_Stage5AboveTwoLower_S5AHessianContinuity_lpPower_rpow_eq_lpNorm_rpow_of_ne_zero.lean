-- Prove2me | Theorems.hex_a7.hex_8e.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_lpPower_rpow_eq_lpNorm_rpow_of_ne_zero
-- name    : V7.Stage5AboveTwoLower.S5AHessianContinuity.lpPower_rpow_eq_lpNorm_rpow_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:21:25.411344+00:00
-- url     : https://prove2.me/theorems/a78e00b8-880e-4271-afb9-4e00b6024ef1
-- title:
--   S5 AHessian Continuity: lp Power rpow eq lp Norm rpow of ne zero
-- statement:
--   The S5 AHessian Continuity construction uses the lp Power rpow eq lp Norm rpow of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L22-L27
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AHessianContinuity/HessianContinuity.lean#L22-L27

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair

theorem V7.Stage5AboveTwoLower.S5AHessianContinuity.lpPower_rpow_eq_lpNorm_rpow_of_ne_zero {r a : ℝ}
    (hr : r ≠ 0) {d : ℕ} (x : Point d) (hx : x ≠ 0) :
    O3.lpPower r x ^ a = O3.lpNorm r x ^ (r * a) := by sorry
