-- Prove2me | Theorems.hex_d9.hex_56.Thm_GlobalTheory_LeviCut_RankTwoProof_coef_succ_mul
-- name    : GlobalTheory.LeviCut.RankTwoProof.coef_succ_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:37:17.128866+00:00
-- url     : https://prove2.me/theorems/d956a2af-d746-547d-abb4-539d31769ec2
-- title:
--   Rank Two Proof: coef succ mul
-- statement:
--   The Rank Two Proof construction uses the coef succ mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoConsecutiveProjectorInvariance.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoConsecutiveProjectorInvariance.lean#L12-L20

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

theorem GlobalTheory.LeviCut.RankTwoProof.coef_succ_mul (i k : ℕ) :
    coef i (k + 1) * (((k : ℚ) + 1) * ((k : ℚ) + i + 2)) = - coef i k := by sorry
