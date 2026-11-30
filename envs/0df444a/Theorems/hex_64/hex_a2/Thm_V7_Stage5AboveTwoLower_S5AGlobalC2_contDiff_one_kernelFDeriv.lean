-- Prove2me | Theorems.hex_64.hex_a2.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_contDiff_one_kernelFDeriv
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.contDiff_one_kernelFDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:49:30.059015+00:00
-- url     : https://prove2.me/theorems/64a2114b-24ec-5c6b-b6d4-87295d021310
-- title:
--   S5 AGlobal C2: cont Diff one kernel FDeriv
-- statement:
--   The S5 AGlobal C2 construction uses the cont Diff one kernel FDeriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Calculus.lean#L34-L40
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Calculus.lean#L34-L40

import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.contDiff_one_kernelFDeriv {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    ContDiff ℝ 1 (kernelFDeriv (d := d) r theta) := by sorry
