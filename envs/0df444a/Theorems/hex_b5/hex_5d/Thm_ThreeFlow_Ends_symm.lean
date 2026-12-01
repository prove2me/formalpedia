-- Prove2me | Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
-- name    : ThreeFlow.Ends.symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:28.315391+00:00
-- url     : https://prove2.me/theorems/b55dd317-80ed-5e7e-b25b-9fcf63832f29
-- title:
--   Ends: symm
-- statement:
--   The Ends construction uses the symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L38-L38
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L38-L38

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {e : E} {a b : V}

theorem ThreeFlow.Ends.symm (h : Ends M e a b) : Ends M e b a := by sorry
