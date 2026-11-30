-- Prove2me | Theorems.hex_4f.hex_12.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtNonInt_det_restrictScalars_complex_a6b05f615435
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtNonInt_det_restrictScalars_complex_a6b05f615435
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:23.975539+00:00
-- url     : https://prove2.me/theorems/4f12e9ed-6aff-47c7-b2fc-ff80ed949528
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Ext Non Int det restrict Scalars complex a6b05f615435: P2 M Ground Theory Heights  Heights Effective HS Ext Non Int det restrict Scalars complex a6b05f
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Ext Non Int det restrict Scalars complex a6b05f615435 construction uses the P2 M Ground Theory Heights  Heights Effective HS Ext Non Int det restrict Scalars complex a6b05f615435 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtNonIntChart.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PExtNonIntChart.lean#L14-L17

import Mathlib
import Definitions.hex_45.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Objects
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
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
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtNonInt

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtNonInt_det_restrictScalars_complex_a6b05f615435 {D : ℕ} (L : (Fin D → ℂ) →L[ℂ] (Fin D → ℂ)) :
    (L.restrictScalars ℝ).det = ‖LinearMap.det (L : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«ExtNonInt».«det_restrictScalars_complex» := P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtNonInt_det_restrictScalars_complex_a6b05f615435
