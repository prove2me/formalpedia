-- Prove2me | Theorems.hex_4e.hex_aa.Thm_V7_Stage4AboveTwoFinalTrial_terminal_gradient_le
-- name    : V7.Stage4AboveTwoFinalTrial.terminal_gradient_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:04:14.877051+00:00
-- url     : https://prove2.me/theorems/4eaa1b15-9f6c-4b59-a30a-a92d8949b0c0
-- title:
--   Stage4 Above Two Final Trial: terminal gradient le
-- statement:
--   The Stage4 Above Two Final Trial construction uses the terminal gradient le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/AnalyticBridge.lean#L8-L187
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/AnalyticBridge.lean#L8-L187

import Definitions.hex_c0.hex_25.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Contract
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Definitions.hex_cd.hex_23.Def_V7_Proofs_Stage4AboveTwoFinalTrial_AnalyticBridge
import Theorems.hex_c6.hex_4d.Thm_V7_Stage3BelowTwoS3F_terminal_gradient_le

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F

theorem V7.Stage4AboveTwoFinalTrial.terminal_gradient_le (p eps M D : ℝ) (hp : 2 < p)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (inst : PositiveInstance p d x0) (hDR : inst.R ≤ D)
    (hP : ∀ k < nF p eps M D, cocoPairHolds p M
      (phaseOneObs p eps M D x0 inst.oracle k)
      (phaseOneObs p eps M D x0 inst.oracle (k + 1)))
    (hQ : ∀ k < nD p eps M D, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 inst.oracle k)
      (phaseTwoObs p eps M D x0 inst.oracle (k + 1))) :
    lpNorm (conjugateExponent p)
      (phaseTwoObs p eps M D x0 inst.oracle (nD p eps M D)).gradient ≤ eps := by sorry
