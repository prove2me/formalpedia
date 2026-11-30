-- Prove2me | Theorems.hex_87.hex_26.Thm_V7_Stage1E03_evaluateChecks_error_prior_pass
-- name    : V7.Stage1E03.evaluateChecks_error_prior_pass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:41:55.589337+00:00
-- url     : https://prove2.me/theorems/8726c111-bc24-54dd-9ccd-e2a21fbc24a3
-- title:
--   Stage1 E03: evaluate Checks error prior pass
-- statement:
--   The Stage1 E03 construction uses the evaluate Checks error prior pass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L131-L135
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L131-L135

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.evaluateChecks_error_prior_pass (p M : ℝ)
    {checks prior : List (ObservableGuardCheck d)} {failed} :
    evaluateChecks p M checks = .error (prior, failed) →
      ∀ check ∈ prior.dropLast, CheckHolds p M check := by sorry
