-- Prove2me | Theorems.hex_85.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_det_restrictScalars_8ae29f690008
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_det_restrictScalars_8ae29f690008
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:40.769765+00:00
-- url     : https://prove2.me/theorems/856bc541-cd6a-5078-80d5-b9507c46da14
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell det restrict Scalars 8ae29f690008: P2 M Ground Theory Heights  Heights Effective HS local Shell det restrict Scalars 8ae29f690008
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell det restrict Scalars 8ae29f690008 construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell det restrict Scalars 8ae29f690008 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L49-L55

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell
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
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_det_restrictScalars_8ae29f690008 {D : ℕ} (A : (Fin D → ℂ) →L[ℂ] (Fin D → ℂ)) :
    |(A.restrictScalars ℝ).det| = ‖LinearMap.det (A : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShell_det_restrictScalars» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_det_restrictScalars_8ae29f690008
