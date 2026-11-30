-- Prove2me | Theorems.hex_4f.hex_8e.Thm_V7_Stage1E03_evaluateChecks_error_characterization
-- name    : V7.Stage1E03.evaluateChecks_error_characterization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:06:27.819587+00:00
-- url     : https://prove2.me/theorems/4f8e2eb9-adf5-594f-8d10-ac0dc45354a4
-- title:
--   Stage1 E03: evaluate Checks error characterization
-- statement:
--   The Stage1 E03 construction uses the evaluate Checks error characterization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L66-L118
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L66-L118

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.evaluateChecks_error_characterization (p M : ℝ) :
    ∀ (checks prior : List (ObservableGuardCheck d)) failed,
      evaluateChecks p M checks = .error (prior, failed) →
      prior <+: checks ∧
      prior.getLast? = some failed ∧
      (∀ check ∈ prior.dropLast, CheckHolds p M check) ∧
      ¬ CheckHolds p M failed := by sorry
