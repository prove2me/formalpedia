-- Prove2me | Theorems.hex_a6.hex_35.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_prodX_4644bcfd3095
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_prodX_4644bcfd3095
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:19.006043+00:00
-- url     : https://prove2.me/theorems/a635c3da-93bb-5834-b5ff-49e1acff8960
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog prod X 4644bcfd3095: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog prod X 4644bcfd3095
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog prod X 4644bcfd3095 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated One is Multi Homog prod X 4644bcfd3095 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedOne.lean#L51-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedOne.lean#L51-L68

import Mathlib
import Definitions.hex_57.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedOne
import Definitions.hex_97.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedOne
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedOne
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_prodX_4644bcfd3095 (c : ∀ k, ι k) :
    IsMultiHomog (∏ k, (X ⟨k, c k⟩ : MRingOver S ι)) (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedOne».«isMultiHomog_prodX» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedOne_isMultiHomog_prodX_4644bcfd3095
