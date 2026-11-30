-- Prove2me | Theorems.hex_a6.hex_13.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeCusp_Nz_pos_a36be84c4177
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeCusp_Nz_pos_a36be84c4177
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:58.784237+00:00
-- url     : https://prove2.me/theorems/a61330cb-b11a-59d6-a582-1167a1290fd0
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Cusp Nz pos a36be84c4177: P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Cusp Nz pos a36be84c4177
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Cusp Nz pos a36be84c4177 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line plane Cusp Nz pos a36be84c4177 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CuspData.lean#L271-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CuspData.lean#L271-L292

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeCusp_Nz_pos_a36be84c4177 (II : IntersectionSystem)
    (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2]) (z : (Σ _ : Unit, Fin 2) → ℂ) : 0 < (planeCusp II hII).Nz z planeLine := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«planeCusp_Nz_pos» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_planeCusp_Nz_pos_a36be84c4177
