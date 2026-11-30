-- Prove2me | Theorems.hex_bf.hex_10.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_conj_b18b08bf7075
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_conj_b18b08bf7075
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:41.66123+00:00
-- url     : https://prove2.me/theorems/bf109991-dcb9-5057-84da-b61c15d82552
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free smooth Rep Conj conj b18b08bf7075: P2 M Ground Theory Heights  Heights Lower Bound Free smooth Rep Conj conj b18b08bf7075
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free smooth Rep Conj conj b18b08bf7075 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free smooth Rep Conj conj b18b08bf7075 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/CpRegPhRegOfNonneg.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/CpRegPhRegOfNonneg.lean#L55-L61

import Mathlib
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
import Definitions.hex_08.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineModel
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData BoundedPshData)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_conj_b18b08bf7075 {P : Ideal (MRing ι)} (A : HermLine ι)
    (h : ∃ A' : HermLine ι, A'.a = A.a ∧ IsSmoothHerm A' ∧ IsConjInvariantH A' ∧ ∀ z ∈ mcPts P, A'.h z = A.h z) :
    IsConjInvariantH (smoothRepConj P A) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«smoothRepConj_conj» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_conj_b18b08bf7075
