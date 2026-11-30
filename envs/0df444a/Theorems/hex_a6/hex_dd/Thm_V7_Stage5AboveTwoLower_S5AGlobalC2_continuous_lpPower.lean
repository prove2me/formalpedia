-- Prove2me | Theorems.hex_a6.hex_dd.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuous_lpPower
-- name    : V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_lpPower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:49:16.84243+00:00
-- url     : https://prove2.me/theorems/a6dd9a73-f3d6-5000-899e-64a59213f048
-- title:
--   S5 AGlobal C2: continuous lp Power
-- statement:
--   The S5 AGlobal C2 construction uses the continuous lp Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Continuity.lean#L51-L55
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AGlobalC2/Continuity.lean#L51-L55

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity

theorem V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_lpPower {r : ℝ} (hr : 2 < r) {d : ℕ} :
    Continuous (O3.lpPower (d := d) r) := by sorry
