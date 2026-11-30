-- Prove2me | Theorems.hex_87.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_component_mem_dabefc8cccf1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_component_mem_dabefc8cccf1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:21:42.482845+00:00
-- url     : https://prove2.me/theorems/875b1371-a4c5-5c20-bc28-e6a005dca3f3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover component mem dabefc8cccf1: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover component mem dabefc8cccf1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover component mem dabefc8cccf1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Cover component mem dabefc8cccf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L57-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearCover.lean#L57-L74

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_component_mem_dabefc8cccf1 {A : Ideal (MRingOver S ι)} (hA : IsMultiHomogIdeal A) {v : MRingOver S ι}
    (hv : v ∈ A) (D : K → ℕ) : weightedHomogeneousComponent (blockDeg (ι := ι)) D v ∈ A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearCover».«component_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_component_mem_dabefc8cccf1
