-- Prove2me | Theorems.hex_be.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_scaledFSH_h_ec85c06c18ca
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_scaledFSH_h_ec85c06c18ca
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:36:53.91605+00:00
-- url     : https://prove2.me/theorems/be1d7030-62bd-5427-ac13-739f7370023c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel scaled FSH h ec85c06c18ca: P2 M Ground Theory Heights  Heights Hilbert Samuel scaled FSH h ec85c06c18ca
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel scaled FSH h ec85c06c18ca construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel scaled FSH h ec85c06c18ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsScaledFSTopPos.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsScaledFSTopPos.lean#L23-L25

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
import Definitions.hex_5d.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSTopPos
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_scaledFSH_h_ec85c06c18ca {K : Type} [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (z : (Σ k, ι k) → ℂ) :
    (scaledFSH ι).h z = (∏ k, (fsMetric (ι k)).ρ (fun i => z ⟨k, i⟩)) * Real.exp 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«scaledFSH_h» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_scaledFSH_h_ec85c06c18ca
