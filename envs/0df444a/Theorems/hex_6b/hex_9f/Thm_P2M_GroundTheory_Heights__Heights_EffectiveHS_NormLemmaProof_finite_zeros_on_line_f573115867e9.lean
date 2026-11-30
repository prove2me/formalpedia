-- Prove2me | Theorems.hex_6b.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_finite_zeros_on_line_f573115867e9
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_finite_zeros_on_line_f573115867e9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:26.845075+00:00
-- url     : https://prove2.me/theorems/6b9f4dd2-6c16-5ebd-98da-09ce649e3427
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof finite zeros on line f573115867e9: P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof finite zeros on line f573115867e9
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof finite zeros on line f573115867e9 construction uses the P2 M Ground Theory Heights  Heights Effective HS Norm Lemma Proof finite zeros on line f573115867e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L198-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNormLemmaX.lean#L198-L223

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_finite_zeros_on_line_f573115867e9 {n : ℕ} (De : MvPolynomial (Fin n) ℂ)
    (h0 : MvPolynomial.eval 0 De ≠ 0) (v : Fin n → ℂ) :
    {t : ℂ | MvPolynomial.eval (t • v) De = 0}.Finite := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«NormLemmaProof».«finite_zeros_on_line» := P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_finite_zeros_on_line_f573115867e9
