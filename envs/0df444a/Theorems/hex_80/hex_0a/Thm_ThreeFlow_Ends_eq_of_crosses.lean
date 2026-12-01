-- Prove2me | Theorems.hex_80.hex_0a.Thm_ThreeFlow_Ends_eq_of_crosses
-- name    : ThreeFlow.Ends.eq_of_crosses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:47:02.428307+00:00
-- url     : https://prove2.me/theorems/800a620a-d6be-525e-87fd-7aa67228b18e
-- title:
--   Ends: eq of crosses
-- statement:
--   The Ends construction uses the eq of crosses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L218-L222
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L218-L222

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Ends.eq_of_crosses {M : MG V E} {e : E} {a b w : V} (h : Ends M e a b)
    (hc : Crosses M {w} e) : w = a ∨ w = b := by sorry
