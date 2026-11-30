-- Prove2me | Theorems.hex_b8.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_chartRingZ_le_blockFnField_f106567dd7dc
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_chartRingZ_le_blockFnField_f106567dd7dc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:38.536142+00:00
-- url     : https://prove2.me/theorems/b884e666-3846-5c61-a77c-b1e2bd103cc1
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Graph chart Ring Z le block Fn Field f106567dd7dc: P2 M Ground Theory Heights  Heights Targets Lift Block Graph chart Ring Z le block Fn Field f1
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Graph chart Ring Z le block Fn Field f106567dd7dc construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Graph chart Ring Z le block Fn Field f106567dd7dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L37-L47

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_68.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockGraph
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω]
variable [CharZero Ω] [Fintype K] [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_chartRingZ_le_blockFnField_f106567dd7dc (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {x : Ω} (hx : x ∈ chartRingZ y c) :
    x ∈ blockFnField y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockGraph».«chartRingZ_le_blockFnField» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_chartRingZ_le_blockFnField_f106567dd7dc
