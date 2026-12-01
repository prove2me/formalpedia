-- Prove2me | Theorems.hex_8b.hex_39.Thm_ThreeFlow_Ends_eq_or_eq
-- name    : ThreeFlow.Ends.eq_or_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:29:34.024457+00:00
-- url     : https://prove2.me/theorems/8b396c7d-615b-5e39-a40f-dca153ff84ec
-- title:
--   Ends: eq or eq
-- statement:
--   The Ends construction uses the eq or eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L56-L58
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L56-L58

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
variable {M : MG V E} {e : E} {a b x y : V}

theorem ThreeFlow.Ends.eq_or_eq (h : Ends M e a b) (h' : Ends M e x y) : x = a ∨ x = b := by sorry
