-- Prove2me | Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
-- name    : ThreeFlow.Ends.mem_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:29:34.121992+00:00
-- url     : https://prove2.me/theorems/64316abd-0b2a-5f11-96d4-9d0296912806
-- title:
--   Ends: mem cut
-- statement:
--   The Ends construction uses the mem cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L52-L54
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L52-L54

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {e : E} {a b x y : V}

theorem ThreeFlow.Ends.mem_cut (h : Ends M e a b) (hab : a ≠ b) : e ∈ M.cut {a} := by sorry
