-- Prove2me | Theorems.hex_75.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_isMultiHomog_iff_f6cbc211a015
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_isMultiHomog_iff_f6cbc211a015
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:25:36.142395+00:00
-- url     : https://prove2.me/theorems/7564fdc7-b34d-5f0c-8e3a-6d322638182c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded is Multi Homog iff f6cbc211a015: P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded is Multi Homog iff f6cbc211a015
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded is Multi Homog iff f6cbc211a015 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded is Multi Homog iff f6cbc211a015 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L26-L38

import Mathlib
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.QuotPartGraded
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_isMultiHomog_iff_f6cbc211a015 (p : MRingOver S ι) (a : K → ℕ) :
    IsMultiHomog p a ↔ IsWeightedHomogeneous (blockWeight ι) p (fun k => (a k : ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«QuotPartGraded».«isMultiHomog_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_isMultiHomog_iff_f6cbc211a015
