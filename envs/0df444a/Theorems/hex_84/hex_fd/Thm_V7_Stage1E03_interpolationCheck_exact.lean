-- Prove2me | Theorems.hex_84.hex_fd.Thm_V7_Stage1E03_interpolationCheck_exact
-- name    : V7.Stage1E03.interpolationCheck_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:26:21.627195+00:00
-- url     : https://prove2.me/theorems/84fd890d-01c2-4f09-9a5a-6487c2775a8a
-- title:
--   Stage1 E03: interpolation Check exact
-- statement:
--   The Stage1 E03 construction uses the interpolation Check exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L21-L23
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L21-L23

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.interpolationCheck_exact (oracle : PairOracle d) (x y : Point d) :
    interpolationCheck (oracle.observe x) (oracle.observe y) =
      exactGuardCheck .interpolation oracle x y := by sorry
