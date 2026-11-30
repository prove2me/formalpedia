-- Prove2me | Theorems.hex_a3.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_boxIntegral_apply_fc070ab325d7
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_boxIntegral_apply_fc070ab325d7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:29:39.992162+00:00
-- url     : https://prove2.me/theorems/a3bb0378-e1cc-5842-bacd-9fb85ead8e46
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof box Integral apply fc070ab325d7: P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof box Integral apply fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof box Integral apply fc070ab325d7 construction uses the P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof box Integral apply fc070ab325d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocUnifAnalytic.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocUnifAnalytic.lean#L128-L130

import Mathlib
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_5d.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocUnifAnalytic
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
open Set Filter Topology Complex MeasureTheory Metric
open scoped Real
open GroundTheory.Heights₂.Heights.EffectiveHS.LocUnifAnalyticProof

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_boxIntegral_apply_fc070ab325d7 {D : ℕ} (c : Fin D → ℂ) {r : ℝ} (hr : 0 ≤ r) (κ : C(torusSet c r, ℂ)) :
    boxIntegral c hr κ = ∫ θ in Icc (0 : Fin D → ℝ) (fun _ => 2 * π),
        κ ⟨torusMap c (fun _ => r) θ, torusMap_mem c hr θ⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«LocUnifAnalyticProof».«boxIntegral_apply» := P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_boxIntegral_apply_fc070ab325d7
