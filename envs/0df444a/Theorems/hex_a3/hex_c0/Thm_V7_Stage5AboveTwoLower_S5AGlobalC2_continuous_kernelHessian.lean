-- Prove2me | Theorems.hex_a3.hex_c0.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuous_kernelHessian
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_kernelHessian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:29:46.522313+00:00
-- url     : https://prove2.me/theorems/a3c0e83c-6457-4af6-a68b-4bbd7c45a393
-- title:
--   S5 AGlobal C2: continuous kernel Hessian
-- statement:
--   The exact concrete Hessian is globally continuous in CLM operator norm.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Continuity.lean#L129-L137
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Continuity.lean#L129-L137

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_kernelHessian {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    Continuous (kernelHessian (d := d) r theta) := by sorry
