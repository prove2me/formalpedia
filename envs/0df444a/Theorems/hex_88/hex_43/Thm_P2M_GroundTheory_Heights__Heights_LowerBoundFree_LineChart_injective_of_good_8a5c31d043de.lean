-- Prove2me | Theorems.hex_88.hex_43.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_injective_of_good_8a5c31d043de
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_injective_of_good_8a5c31d043de
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:33:35.996489+00:00
-- url     : https://prove2.me/theorems/88437c70-ab6d-5699-9c24-e467563b2d3d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart injective of good 8a5c31d043de: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart injective of good 8a5c31d043de
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart injective of good 8a5c31d043de construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart injective of good 8a5c31d043de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L49-L54

import Mathlib
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_injective_of_good_8a5c31d043de {Ψ : (((k : Unit) → PBlk 2 k) → ℂ) →ₗ[ℂ] (Fin (1 + 1) → ℂ)}
    (hΨ : IsGoodProj (⊥ : Ideal (MRing (PBlk 2))) Ψ) : Function.Injective Ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«injective_of_good» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_injective_of_good_8a5c31d043de
