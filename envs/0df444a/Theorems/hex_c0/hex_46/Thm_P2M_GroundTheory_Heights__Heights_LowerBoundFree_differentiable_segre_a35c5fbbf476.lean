-- Prove2me | Theorems.hex_c0.hex_46.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_differentiable_segre_a35c5fbbf476
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_differentiable_segre_a35c5fbbf476
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:50.760525+00:00
-- url     : https://prove2.me/theorems/c046b8f3-a4db-53a2-8fff-e9dad3f8eeb5
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free differentiable segre a35c5fbbf476: P2 M Ground Theory Heights  Heights Lower Bound Free differentiable segre a35c5fbbf476
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free differentiable segre a35c5fbbf476 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free differentiable segre a35c5fbbf476 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBoundaryPtsNull.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBoundaryPtsNull.lean#L20-L24

import Mathlib
import Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
import Definitions.hex_9e.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBoundaryPtsNull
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_differentiable_segre_a35c5fbbf476 {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] :
    Differentiable ℂ (segre : ((Σ k, ι k) → ℂ) → ((k : K) → ι k) → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«differentiable_segre» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_differentiable_segre_a35c5fbbf476
