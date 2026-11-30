-- Prove2me | Theorems.hex_7c.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_pow_le_sqrt_det_gram_a54bc1b65f7d
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_pow_le_sqrt_det_gram_a54bc1b65f7d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:54.796316+00:00
-- url     : https://prove2.me/theorems/7c1ac874-2068-5250-9d4f-934bf162f6a6
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements pow le sqrt det gram a54bc1b65f7d: P2 M Ground Theory Heights  Heights Nine Statements pow le sqrt det gram a54bc1b65f7d
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements pow le sqrt det gram a54bc1b65f7d construction uses the P2 M Ground Theory Heights  Heights Nine Statements pow le sqrt det gram a54bc1b65f7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PowLeSqrtDetGram.lean#L11-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PowLeSqrtDetGram.lean#L11-L108

import Mathlib
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_a7.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PowLeSqrtDetGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MeasureTheory Module

theorem P2M_GroundTheory_Heights__Heights_NineStatements_pow_le_sqrt_det_gram_a54bc1b65f7d {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m : ℕ} (b : Fin m → V) (hb : LinearIndependent ℝ b) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmin : ∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → lam ≤ ‖x‖) :
    (lam / Real.sqrt m) ^ m ≤ Real.sqrt (Matrix.gram ℝ b).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«pow_le_sqrt_det_gram» := P2M_GroundTheory_Heights__Heights_NineStatements_pow_le_sqrt_det_gram_a54bc1b65f7d
