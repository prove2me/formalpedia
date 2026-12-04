-- Prove2me | Theorems.hex_b7.hex_a0.Thm_GlobalTheory_LeviCut_RankOnePf_rankOne_H_Y_pow
-- name    : GlobalTheory.LeviCut.RankOnePf.rankOne_H_Y_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:37:00.0812+00:00
-- url     : https://prove2.me/theorems/b7a0504d-3be3-57b0-8082-323ebfe0f524
-- title:
--   Rank One Pf: rank One H Y pow
-- statement:
--   The Rank One Pf construction uses the rank One H Y pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneProjectorWeightZeroInvariance.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneProjectorWeightZeroInvariance.lean#L21-L29

import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneProjectorWeightZeroInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.LeviCut
open GlobalTheory.LeviCut.RankOnePf
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem GlobalTheory.LeviCut.RankOnePf.rankOne_H_Y_pow (Y H : Module.End ℚ W) (hHY : ∀ w, H (Y w) = Y (H w) - (2 : ℚ) • Y w)
    (k : ℕ) (w : W) : H ((Y ^ k) w) = (Y ^ k) (H w) - ((2 * k : ℕ) : ℚ) • (Y ^ k) w := by sorry
