-- Prove2me | Theorems.hex_a2.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_nonneg_of_isWeightedHomogeneous_8d3e49e5f799
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_nonneg_of_isWeightedHomogeneous_8d3e49e5f799
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:27:02.618946+00:00
-- url     : https://prove2.me/theorems/a2643213-59ff-48a7-b64b-ac86e34f1aac
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded nonneg of is Weighted Homogeneous 8d3e49e5f799: P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded nonneg of is Wei
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded nonneg of is Weighted Homogeneous 8d3e49e5f799 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Quot Part Graded nonneg of is Weighted Homogeneous 8d3e49e5f799 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PQuotPartGraded.lean#L40-L45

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_nonneg_of_isWeightedHomogeneous_8d3e49e5f799 {p : MRingOver S ι} {c : K → ℤ}
    (hp : IsWeightedHomogeneous (blockWeight ι) p c) (h0 : p ≠ 0) : ∀ k, 0 ≤ c k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«QuotPartGraded».«nonneg_of_isWeightedHomogeneous» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_nonneg_of_isWeightedHomogeneous_8d3e49e5f799
