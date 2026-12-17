-- Prove2me | Theorems.hex_9f.hex_80.Thm_P2M_GlobalTheory_ModelHodgeBlocks_push_expand__f4b4545dbe00
-- name    : P2M_GlobalTheory_ModelHodgeBlocks_push_expand__f4b4545dbe00
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:12:09.082939+00:00
-- url     : https://prove2.me/theorems/9f8033af-bf29-5173-bb80-7fec95f740ff
-- title:
--   P2 M Global Theory Model Hodge Blocks push expand  f4b4545dbe00: P2 M Global Theory Model Hodge Blocks push expand  f4b4545dbe00
-- statement:
--   The P2 M Global Theory Model Hodge Blocks push expand  f4b4545dbe00 construction uses the P2 M Global Theory Model Hodge Blocks push expand  f4b4545dbe00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramPosDefQuotient.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramPosDefQuotient.lean#L26-L31

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_92.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open GlobalTheory GlobalTheory.ModelHodgeBlocks

theorem P2M_GlobalTheory_ModelHodgeBlocks_push_expand__f4b4545dbe00 {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) (Y : Matrix (Fin q) (Fin p) ℂ)
    (N : Matrix (Fin q) (Fin q) ℂ) :
    (1 + X * N * Y) * (1 - X * Y) = 1 + X * (N * (1 - Y * X) - 1) * Y := by sorry

alias «GlobalTheory».«ModelHodgeBlocks».«push_expand'» := P2M_GlobalTheory_ModelHodgeBlocks_push_expand__f4b4545dbe00
