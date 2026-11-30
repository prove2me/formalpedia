-- Prove2me | Theorems.hex_d8.hex_6d.Thm_V7_Stage1E03_evaluateChecks_error_failed
-- name    : V7.Stage1E03.evaluateChecks_error_failed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:06:16.595479+00:00
-- url     : https://prove2.me/theorems/d86d5fe2-f4b0-5afb-bc62-2ed40ae9c632
-- title:
--   Stage1 E03: evaluate Checks error failed
-- statement:
--   The Stage1 E03 construction uses the evaluate Checks error failed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L137-L141
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L137-L141

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.evaluateChecks_error_failed (p M : ℝ)
    {checks prior : List (ObservableGuardCheck d)} {failed} :
    evaluateChecks p M checks = .error (prior, failed) →
      ¬ CheckHolds p M failed := by sorry
