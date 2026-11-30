-- Prove2me | Theorems.hex_ae.hex_11.Thm_V7_Stage4AboveTwoFinalTrial_antiDiagonal_alpha
-- name    : V7.Stage4AboveTwoFinalTrial.antiDiagonal_alpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:34:18.10107+00:00
-- url     : https://prove2.me/theorems/ae119cd0-dc96-589f-b55d-f3589bc2c4b3
-- title:
--   Stage4 Above Two Final Trial: anti Diagonal alpha
-- statement:
--   The Stage4 Above Two Final Trial construction uses the anti Diagonal alpha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L176-L193
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L176-L193

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_1f.hex_2c.Thm_V7_Stage3BelowTwoS3F_antiDiagonal_alpha

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial

theorem V7.Stage4AboveTwoFinalTrial.antiDiagonal_alpha (p eta : ℝ) (n k : ℕ) (hk : k < n)
    (Z : VectorSeq d) :
    weightedSum (k + 1) (fun i => alpha p eta n (n - i) (n - 1 - k)) Z =
      increment p eta n (n - 1 - k) • Z k := by sorry
