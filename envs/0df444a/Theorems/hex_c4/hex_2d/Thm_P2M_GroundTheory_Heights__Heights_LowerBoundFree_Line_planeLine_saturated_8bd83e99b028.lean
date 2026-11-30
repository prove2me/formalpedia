-- Prove2me | Theorems.hex_c4.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_saturated_8bd83e99b028
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_saturated_8bd83e99b028
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:05.056677+00:00
-- url     : https://prove2.me/theorems/c42dbbee-619e-5a1e-8b4b-290bc54e6535
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Line saturated 8bd83e99b028: P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Line saturated 8bd83e99b028
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Line saturated 8bd83e99b028 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Line saturated 8bd83e99b028 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CuspData.lean#L257-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CuspData.lean#L257-L261

import Mathlib
import Definitions.hex_a8.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_EqZeroOfIsIsoSub
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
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
open ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GaussianInt

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_saturated_8bd83e99b028 : IsSaturated planeLine := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«planeLine_saturated» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_saturated_8bd83e99b028
