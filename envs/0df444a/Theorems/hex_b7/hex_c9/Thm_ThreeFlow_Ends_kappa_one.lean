-- Prove2me | Theorems.hex_b7.hex_c9.Thm_ThreeFlow_Ends_kappa_one
-- name    : ThreeFlow.Ends.kappa_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:28.889874+00:00
-- url     : https://prove2.me/theorems/b7c9fefd-c2ce-5d0c-ac88-9157d7ca6875
-- title:
--   Ends: kappa one
-- statement:
--   The Ends construction uses the kappa one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L49-L55
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L49-L55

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

theorem ThreeFlow.Ends.kappa_one (h : Ends M e a b) (hab : a ≠ b) :
    kappa M (fun _ => 1) a e = 1 ∨ kappa M (fun _ => 1) a e = -1 := by sorry
