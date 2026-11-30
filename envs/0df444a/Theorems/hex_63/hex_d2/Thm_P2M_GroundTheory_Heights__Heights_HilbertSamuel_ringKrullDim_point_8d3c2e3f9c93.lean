-- Prove2me | Theorems.hex_63.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ringKrullDim_point_8d3c2e3f9c93
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ringKrullDim_point_8d3c2e3f9c93
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:44:01.606004+00:00
-- url     : https://prove2.me/theorems/63d2832a-4d84-4401-9073-15dc7ac2a86b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel ring Krull Dim point 8d3c2e3f9c93: P2 M Ground Theory Heights  Heights Hilbert Samuel ring Krull Dim point 8d3c2e3f9c93
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel ring Krull Dim point 8d3c2e3f9c93 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel ring Krull Dim point 8d3c2e3f9c93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsEulerHilbert.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsEulerHilbert.lean#L22-L27

import Mathlib
import Definitions.hex_61.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedModOfSubsingleton
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultigradedHilbertPolynomial
import Definitions.hex_84.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEventualPolynomial
import Definitions.hex_7d.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEulerHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ringKrullDim_point_8d3c2e3f9c93 :
    ringKrullDim (MRingOver ℚ pointIdx ⧸ (⊥ : Ideal (MRingOver ℚ pointIdx))) =
      ((0 + Fintype.card Unit : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ringKrullDim_point» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ringKrullDim_point_8d3c2e3f9c93
