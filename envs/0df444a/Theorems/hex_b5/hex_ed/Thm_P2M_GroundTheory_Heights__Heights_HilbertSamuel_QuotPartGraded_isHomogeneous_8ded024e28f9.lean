-- Prove2me | Theorems.hex_b5.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_isHomogeneous_8ded024e28f9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_isHomogeneous_8ded024e28f9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:42.955287+00:00
-- url     : https://prove2.me/theorems/b5edea6a-36e6-52a8-baef-1786b9a4ed3b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded is Homogeneous 8ded024e28f9: P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded is Homogeneous 8ded024e28f9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded is Homogeneous 8ded024e28f9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded is Homogeneous 8ded024e28f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L75-L81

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
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_isHomogeneous_8ded024e28f9 {V : Ideal (MRingOver S ι)} (hV : IsMultiHomogIdeal V) :
    V.IsHomogeneous (weightedHomogeneousSubmodule S (blockWeight ι)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«QuotPartGraded».«isHomogeneous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_isHomogeneous_8ded024e28f9
