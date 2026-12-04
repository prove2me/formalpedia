-- Prove2me | Theorems.hex_70.hex_9a.Thm_P2M_GlobalTheory_LeviCut_RankTwoProof_pow_succ_apply__5741d29c882a
-- name    : P2M_GlobalTheory_LeviCut_RankTwoProof_pow_succ_apply__5741d29c882a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:40.946427+00:00
-- url     : https://prove2.me/theorems/709add90-fc83-5f91-8ccb-16026fb92fbc
-- title:
--   P2 M Global Theory Levi Cut Rank Two Proof pow succ apply  5741d29c882a: P2 M Global Theory Levi Cut Rank Two Proof pow succ apply  5741d29c882a
-- statement:
--   The P2 M Global Theory Levi Cut Rank Two Proof pow succ apply  5741d29c882a construction uses the P2 M Global Theory Levi Cut Rank Two Proof pow succ apply  5741d29c882a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoConsecutiveProjectorInvariance.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoConsecutiveProjectorInvariance.lean#L22-L23

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_30.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoConsecutiveProjectorInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.RankTwoProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem P2M_GlobalTheory_LeviCut_RankTwoProof_pow_succ_apply__5741d29c882a (Y : Module.End ℚ W) (k : ℕ) (v : W) : (Y ^ (k + 1)) v = Y ((Y ^ k) v) := by sorry

alias «GlobalTheory».«LeviCut».«RankTwoProof».«pow_succ_apply'» := P2M_GlobalTheory_LeviCut_RankTwoProof_pow_succ_apply__5741d29c882a
