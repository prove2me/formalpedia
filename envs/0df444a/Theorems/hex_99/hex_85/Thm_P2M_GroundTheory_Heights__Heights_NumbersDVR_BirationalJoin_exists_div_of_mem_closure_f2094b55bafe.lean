-- Prove2me | Theorems.hex_99.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_exists_div_of_mem_closure_f2094b55bafe
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_exists_div_of_mem_closure_f2094b55bafe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:52:02.879408+00:00
-- url     : https://prove2.me/theorems/99856768-54ce-5f8a-bbc7-21be8d6da636
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Birational Join exists div of mem closure f2094b55bafe: P2 M Ground Theory Heights  Heights Numbers DVR Birational Join exists div of mem closure f2094b
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Birational Join exists div of mem closure f2094b55bafe construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Birational Join exists div of mem closure f2094b55bafe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinBirationalJoin.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinBirationalJoin.lean#L67-L74

import Mathlib
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitLine
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord fnField)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type} {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_exists_div_of_mem_closure_f2094b55bafe (S : Subalgebra O Ω) {x : Ω}
    (hx : x ∈ Subfield.closure (S : Set Ω)) : ∃ a ∈ S, ∃ b ∈ S, x = a / b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BirationalJoin».«exists_div_of_mem_closure» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_exists_div_of_mem_closure_f2094b55bafe
