-- Prove2me | Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
-- name    : V7.Stage4AboveTwoFinalTrial.weight_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:53.163055+00:00
-- url     : https://prove2.me/theorems/6a8a414e-9b82-4e12-adae-32bb9989825c
-- title:
--   Stage4 Above Two Final Trial: weight at
-- statement:
--   The Stage4 Above Two Final Trial construction uses the weight at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Coefficients.lean#L36-L38
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Coefficients.lean#L36-L38

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoFinalTrial

theorem V7.Stage4AboveTwoFinalTrial.weight_at {p eta : ℝ} {n : ℕ} :
    weight p eta n n = aboveGamma p eta n * (n : ℝ) ^ (2 : ℕ) := by sorry
