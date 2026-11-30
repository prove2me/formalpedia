-- Prove2me | Theorems.hex_51.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_a_d9ac1d35d747
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_a_d9ac1d35d747
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:40.589457+00:00
-- url     : https://prove2.me/theorems/51751c0c-8c30-5fd8-a0bc-b70dc46a4bae
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free smooth Rep Conj a d9ac1d35d747: P2 M Ground Theory Heights  Heights Lower Bound Free smooth Rep Conj a d9ac1d35d747
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free smooth Rep Conj a d9ac1d35d747 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free smooth Rep Conj a d9ac1d35d747 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/CpRegPhRegOfNonneg.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/CpRegPhRegOfNonneg.lean#L48-L53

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_a_d9ac1d35d747 (P : Ideal (MRing ι)) (A : HermLine ι) : (smoothRepConj P A).a = A.a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«smoothRepConj_a» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_smoothRepConj_a_d9ac1d35d747
