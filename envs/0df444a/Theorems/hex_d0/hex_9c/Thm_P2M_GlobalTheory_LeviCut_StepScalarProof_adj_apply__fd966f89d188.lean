-- Prove2me | Theorems.hex_d0.hex_9c.Thm_P2M_GlobalTheory_LeviCut_StepScalarProof_adj_apply__fd966f89d188
-- name    : P2M_GlobalTheory_LeviCut_StepScalarProof_adj_apply__fd966f89d188
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:48:21.477987+00:00
-- url     : https://prove2.me/theorems/d09cac5a-5ece-5024-b453-8e2282b939f1
-- title:
--   P2 M Global Theory Levi Cut Step Scalar Proof adj apply  fd966f89d188: P2 M Global Theory Levi Cut Step Scalar Proof adj apply  fd966f89d188
-- statement:
--   The P2 M Global Theory Levi Cut Step Scalar Proof adj apply  fd966f89d188 construction uses the P2 M Global Theory Levi Cut Step Scalar Proof adj apply  fd966f89d188 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorValueHighestWeightVector.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorValueHighestWeightVector.lean#L8-L9

import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_41.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorValueHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.StepScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem P2M_GlobalTheory_LeviCut_StepScalarProof_adj_apply__fd966f89d188 (x S : Module.End ℚ V) : adj x S = x * S - S * x := by sorry

alias «GlobalTheory».«LeviCut».«StepScalarProof».«adj_apply'» := P2M_GlobalTheory_LeviCut_StepScalarProof_adj_apply__fd966f89d188
