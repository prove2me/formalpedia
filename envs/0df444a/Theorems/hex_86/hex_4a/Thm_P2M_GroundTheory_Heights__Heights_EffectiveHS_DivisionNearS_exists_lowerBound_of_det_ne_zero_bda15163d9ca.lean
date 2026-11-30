-- Prove2me | Theorems.hex_86.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_lowerBound_of_det_ne_zero_bda15163d9ca
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_lowerBound_of_det_ne_zero_bda15163d9ca
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:20:55.811092+00:00
-- url     : https://prove2.me/theorems/864ac16d-e971-4a54-88b7-244009bd375e
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S exists lower Bound of det ne zero bda15163d9ca: P2 M Ground Theory Heights  Heights Effective HS Division Near S exists lower Bound of
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S exists lower Bound of det ne zero bda15163d9ca construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S exists lower Bound of det ne zero bda15163d9ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSLocal.lean#L33-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSLocal.lean#L33-L60

import Mathlib
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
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
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_lowerBound_of_det_ne_zero_bda15163d9ca {D : ℕ} {σ : (Fin D → ℂ) → (Fin D → ℂ)}
    {L : (Fin D → ℂ) →L[ℂ] (Fin D → ℂ)} {w₀ : Fin D → ℂ} (hσ : HasFDerivAt σ L w₀)
    (hL : LinearMap.det (L : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ)) ≠ 0) (h0 : σ w₀ = 0) :
    ∃ κ > (0 : ℝ), ∀ᶠ w in 𝓝 w₀, κ * ‖w - w₀‖ ≤ ‖σ w‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«exists_lowerBound_of_det_ne_zero» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_lowerBound_of_det_ne_zero_bda15163d9ca
