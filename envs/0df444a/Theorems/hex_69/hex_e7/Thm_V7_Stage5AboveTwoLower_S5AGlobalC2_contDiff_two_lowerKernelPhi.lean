-- Prove2me | Theorems.hex_69.hex_e7.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_contDiff_two_lowerKernelPhi
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.contDiff_two_lowerKernelPhi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:00.719155+00:00
-- url     : https://prove2.me/theorems/69e792f5-628c-40dd-b935-1108851023f9
-- title:
--   S5 AGlobal C2: cont Diff two lower Kernel Phi
-- statement:
--   Genuine global `C²` closure for the fixed scalar smoothing kernel.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Calculus.lean#L43-L52
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Calculus.lean#L43-L52

import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.contDiff_two_lowerKernelPhi {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    ContDiff ℝ 2 (lowerKernelPhi (d := d) r theta) := by sorry
