-- Prove2me | Theorems.hex_91.hex_9d.Thm_P2M_GlobalTheory_LeviCut_RankTwoProof_comm_sub__235ced954784
-- name    : P2M_GlobalTheory_LeviCut_RankTwoProof_comm_sub__235ced954784
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:12.702822+00:00
-- url     : https://prove2.me/theorems/919d0208-cb32-5c5d-9548-4365bfbb3c1d
-- title:
--   P2 M Global Theory Levi Cut Rank Two Proof comm sub  235ced954784: P2 M Global Theory Levi Cut Rank Two Proof comm sub  235ced954784
-- statement:
--   The P2 M Global Theory Levi Cut Rank Two Proof comm sub  235ced954784 construction uses the P2 M Global Theory Levi Cut Rank Two Proof comm sub  235ced954784 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoConsecutiveProjectorInvariance.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoConsecutiveProjectorInvariance.lean#L25-L27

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

theorem P2M_GlobalTheory_LeviCut_RankTwoProof_comm_sub__235ced954784 (A B X x y : Module.End ℚ W) (h1 : A * X - X * A = x) (h2 : B * X - X * B = y) :
    (A - B) * X - X * (A - B) = x - y := by sorry

alias «GlobalTheory».«LeviCut».«RankTwoProof».«comm_sub'» := P2M_GlobalTheory_LeviCut_RankTwoProof_comm_sub__235ced954784
