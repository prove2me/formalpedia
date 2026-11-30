-- Prove2me | Theorems.hex_8f.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_family_931f5c881113
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_family_931f5c881113
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:53:41.006337+00:00
-- url     : https://prove2.me/theorems/8fb01341-6877-4e3d-b643-efc39380b8cb
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Line family 931f5c881113: P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Line family 931f5c881113
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Line family 931f5c881113 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Line family 931f5c881113 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CuspData.lean#L263-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CuspData.lean#L263-L269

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_family_931f5c881113 : ∃ ρ v, IsNzFamily planeLine ρ v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«planeLine_family» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeLine_family_931f5c881113
