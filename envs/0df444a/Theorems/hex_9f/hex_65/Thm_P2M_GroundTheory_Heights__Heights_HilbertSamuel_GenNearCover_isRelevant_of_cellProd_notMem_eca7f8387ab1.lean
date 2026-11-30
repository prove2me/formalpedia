-- Prove2me | Theorems.hex_9f.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isRelevant_of_cellProd_notMem_eca7f8387ab1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isRelevant_of_cellProd_notMem_eca7f8387ab1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:21:40.133229+00:00
-- url     : https://prove2.me/theorems/9f657bfa-6c60-57cf-9b2a-1dd2f5f6b83a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover is Relevant of cell Prod not Mem eca7f8387ab1: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover is Relevant of cell P
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover is Relevant of cell Prod not Mem eca7f8387ab1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover is Relevant of cell Prod not Mem eca7f8387ab1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L100-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L100-L111

import Mathlib
import Definitions.hex_06.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearCover
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_03.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearCover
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearCover
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {S : Type*} [CommRing S] {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*}
  [∀ k, Fintype (ι k)]
omit [DecidableEq K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isRelevant_of_cellProd_notMem_eca7f8387ab1 {I : ∀ k, Finset (ι k)} (hI : ∀ k, (I k).Nonempty)
    {W : Ideal (MRingOver S ι)} (hW : cellProd S I ∉ W) : IsRelevant W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearCover».«isRelevant_of_cellProd_notMem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isRelevant_of_cellProd_notMem_eca7f8387ab1
