-- Prove2me | Theorems.hex_6a.hex_58.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_cauchy_polydisc_3d7ddf488cc0
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_cauchy_polydisc_3d7ddf488cc0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:29:42.522034+00:00
-- url     : https://prove2.me/theorems/6a584c4f-44fd-4ed2-988b-c414553e215a
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof cauchy polydisc 3d7ddf488cc0: P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof cauchy polydisc 3d7ddf48
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof cauchy polydisc 3d7ddf488cc0 construction uses the P2 M Ground Theory Heights  Heights Effective HS Loc Unif Analytic Proof cauchy polydisc 3d7ddf488cc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocUnifAnalytic.lean#L20-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocUnifAnalytic.lean#L20-L94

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_cauchy_polydisc_3d7ddf488cc0 : ∀ (D : ℕ) (g : (Fin D → ℂ) → ℂ) (c : Fin D → ℂ) (r : ℝ),
    ContinuousOn g {w | ∀ j, ‖w j - c j‖ ≤ r} →
    (∀ w ∈ {w : Fin D → ℂ | ∀ j, ‖w j - c j‖ ≤ r}, ∀ j,
      DifferentiableAt ℂ (fun t => g (Function.update w j t)) (w j)) →
    ∀ z : Fin D → ℂ, (∀ j, ‖z j - c j‖ < r) →
      (2 * π * I) ^ D * g z = ∯ w in T(c, fun _ => r), (∏ j, (w j - z j)⁻¹) * g w
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«LocUnifAnalyticProof».«cauchy_polydisc» := P2M_GroundTheory_Heights__Heights_EffectiveHS_LocUnifAnalyticProof_cauchy_polydisc_3d7ddf488cc0
