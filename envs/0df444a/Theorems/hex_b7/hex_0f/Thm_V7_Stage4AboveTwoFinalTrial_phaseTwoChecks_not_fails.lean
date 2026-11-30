-- Prove2me | Theorems.hex_b7.hex_0f.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoChecks_not_fails
-- name    : V7.Stage4AboveTwoFinalTrial.phaseTwoChecks_not_fails
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:18:07.886997+00:00
-- url     : https://prove2.me/theorems/b70ff54a-3e95-5a4e-912b-34023be2af77
-- title:
--   Stage4 Above Two Final Trial: phase Two Checks not fails
-- statement:
--   The Stage4 Above Two Final Trial construction uses the phase Two Checks not fails property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Certificate.lean#L72-L83
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Certificate.lean#L72-L83

import Definitions.hex_cd.hex_23.Def_V7_Proofs_Stage4AboveTwoFinalTrial_AnalyticBridge
import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_54.hex_34.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Certificate
set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F

theorem V7.Stage4AboveTwoFinalTrial.phaseTwoChecks_not_fails (p M eps D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m : ℕ)
    (hholds : ∀ k < m, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 oracle k)
      (phaseTwoObs p eps M D x0 oracle (k + 1))) :
    ∀ check ∈ phaseTwoChecks p eps M D x0 oracle m,
      ¬ GuardFails p M oracle check.failure := by sorry
