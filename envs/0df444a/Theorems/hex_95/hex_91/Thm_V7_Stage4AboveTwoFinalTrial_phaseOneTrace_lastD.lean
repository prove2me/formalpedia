-- Prove2me | Theorems.hex_95.hex_91.Thm_V7_Stage4AboveTwoFinalTrial_phaseOneTrace_lastD
-- name    : V7.Stage4AboveTwoFinalTrial.phaseOneTrace_lastD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:53:10.32369+00:00
-- url     : https://prove2.me/theorems/95913a17-85d2-52ad-a1cb-1c0abbb2f678
-- title:
--   Stage4 Above Two Final Trial: phase One Trace last D
-- statement:
--   The Stage4 Above Two Final Trial construction uses the phase One Trace last D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Ledger.lean#L8-L14
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Ledger.lean#L8-L14

import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Definitions.hex_45.hex_1f.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Ledger
import Theorems.hex_f6.hex_13.Thm_V7_Stage3BelowTwoS3F_phaseOneTrace_lastD

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F

theorem V7.Stage4AboveTwoFinalTrial.phaseOneTrace_lastD (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m : ℕ) :
    (phaseOneNewTrace p eps M D x0 oracle m).getLastD
      (phaseOneObs p eps M D x0 oracle 0) = phaseOneObs p eps M D x0 oracle m := by sorry
