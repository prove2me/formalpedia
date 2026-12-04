-- Prove2me | Theorems.hex_49.hex_cc.Thm_GlobalTheory_LeviCut_RankTwoProof_eig_pow
-- name    : GlobalTheory.LeviCut.RankTwoProof.eig_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:27:08.242234+00:00
-- url     : https://prove2.me/theorems/49cc1213-3687-5acf-8942-b03334a66575
-- title:
--   Rank Two Proof: eig pow
-- statement:
--   The Rank Two Proof construction uses the eig pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoConsecutiveProjectorInvariance.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankTwoConsecutiveProjectorInvariance.lean#L29-L37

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

theorem GlobalTheory.LeviCut.RankTwoProof.eig_pow (H X : Module.End ℚ W) (d c : ℚ) (hHX : H * X - X * H = d • X) (v : W)
    (hv : H v = c • v) (k : ℕ) : H ((X ^ k) v) = (c + k * d) • (X ^ k) v := by sorry
