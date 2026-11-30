-- Prove2me | Theorems.hex_c5.hex_77.Thm_V7_Stage3BelowTwoS3F_chainChecks_ledger
-- name    : V7.Stage3BelowTwoS3F.chainChecks_ledger
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:59:17.087205+00:00
-- url     : https://prove2.me/theorems/c577ae17-0551-426a-8630-d577fd0ed26f
-- title:
--   Stage3 Below Two S3 F: chain Checks ledger
-- statement:
--   The Stage3 Below Two S3 F construction uses the chain Checks ledger property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L43-L61
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Ledger.lean#L43-L61

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.chainChecks_ledger (cached : CachedPair d) (trace : List (Observation d)) :
    ConsecutiveGuardLedger cached ⟨trace, chainChecks cached.observation trace,
      .radius cached.observation⟩ := by sorry
