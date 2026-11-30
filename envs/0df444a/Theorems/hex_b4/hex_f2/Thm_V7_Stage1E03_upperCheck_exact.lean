-- Prove2me | Theorems.hex_b4.hex_f2.Thm_V7_Stage1E03_upperCheck_exact
-- name    : V7.Stage1E03.upperCheck_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:23:06.057468+00:00
-- url     : https://prove2.me/theorems/b4f2a457-69b8-5e9b-b692-d05c013b8775
-- title:
--   Stage1 E03: upper Check exact
-- statement:
--   The Stage1 E03 construction uses the upper Check exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L17-L19
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Ledger.lean#L17-L19

import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
set_option autoImplicit true
open V7
open V7.Stage1E03

theorem V7.Stage1E03.upperCheck_exact (oracle : PairOracle d) (x y : Point d) :
    upperCheck (oracle.observe x) (oracle.observe y) =
      exactGuardCheck .upperModel oracle x y := by sorry
