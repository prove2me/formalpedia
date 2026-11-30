-- Prove2me | Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
-- name    : V7.Stage4AboveTwoFinalTrial.weight_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:02.126287+00:00
-- url     : https://prove2.me/theorems/5c7c514d-753e-567c-b9c6-62c8e1382f97
-- title:
--   Stage4 Above Two Final Trial: weight of lt
-- statement:
--   The Stage4 Above Two Final Trial construction uses the weight of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Coefficients.lean#L32-L34
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Coefficients.lean#L32-L34

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoFinalTrial

theorem V7.Stage4AboveTwoFinalTrial.weight_of_lt {p eta : ℝ} {n k : ℕ} (hk : k < n) :
    weight p eta n k = aboveGamma p eta n * ((k : ℝ) + 1) ^ (2 : ℕ) := by sorry
