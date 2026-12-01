-- Prove2me | Theorems.hex_a0.hex_11.Thm_ThreeFlow_Ends_kappa_other
-- name    : ThreeFlow.Ends.kappa_other
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:32.022536+00:00
-- url     : https://prove2.me/theorems/a01166f2-fe58-5014-b8db-fa609d822c1b
-- title:
--   Ends: kappa other
-- statement:
--   The Ends construction uses the kappa other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L40-L43
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L40-L43

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_26.hex_28.Thm_ThreeFlow_Inst_EdgeUV_kappa_other

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {e : E} {a b : V}

theorem ThreeFlow.Ends.kappa_other (h : Ends M e a b) (g : E → ZMod 3) {x : V} (hxa : x ≠ a)
    (hxb : x ≠ b) : kappa M g x e = 0 := by sorry
