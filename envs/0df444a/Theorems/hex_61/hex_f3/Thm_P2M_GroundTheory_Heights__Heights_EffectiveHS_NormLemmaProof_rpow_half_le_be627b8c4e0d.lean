-- Prove2me | Theorems.hex_61.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_rpow_half_le_be627b8c4e0d
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_rpow_half_le_be627b8c4e0d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:40:58.356559+00:00
-- url     : https://prove2.me/theorems/61f3e213-d929-411f-8089-675a27be0684
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof rpow half le be627b8c4e0d: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof rpow half le be627b8c4e0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof rpow half le be627b8c4e0d construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof rpow half le be627b8c4e0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L191-L196

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_rpow_half_le_be627b8c4e0d {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b ^ 2) (m : ℕ) :
    a ^ ((m : ℝ) / 2) ≤ b ^ m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«rpow_half_le» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_rpow_half_le_be627b8c4e0d
