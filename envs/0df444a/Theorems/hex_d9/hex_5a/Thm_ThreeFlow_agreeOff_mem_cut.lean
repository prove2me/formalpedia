-- Prove2me | Theorems.hex_d9.hex_5a.Thm_ThreeFlow_agreeOff_mem_cut
-- name    : ThreeFlow.agreeOff_mem_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:19.350321+00:00
-- url     : https://prove2.me/theorems/d95aede5-f1bf-5849-bc3d-730571d898de
-- title:
--   Three Flow: agree Off mem cut
-- statement:
--   The Three Flow construction uses the agree Off mem cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L30-L41
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L30-L41

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.agreeOff_mem_cut {M M' : MG V E} {F : Finset E} (h : AgreeOff M M' F) (A : Finset V)
    {e : E} (he : e ∉ F) : e ∈ M.cut A ↔ e ∈ M'.cut A := by sorry
