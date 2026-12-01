-- Prove2me | Theorems.hex_9e.hex_bd.Thm_ThreeFlow_PairData_liftVal_ne
-- name    : ThreeFlow.PairData.liftVal_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:23:05.935573+00:00
-- url     : https://prove2.me/theorems/9ebd727b-714c-5755-a356-4e3fc09f56e9
-- title:
--   Pair Data: lift Val ne
-- statement:
--   The Pair Data construction uses the lift Val ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L195-L200
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L195-L200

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
variable {M : MG V E} {u a b : V} {p q : E}

theorem ThreeFlow.PairData.liftVal_ne (h : PairData M u p q a b) {f' : E → ZMod 3} (hp : f' p ≠ 0) :
    liftVal M u p q b f' q ≠ 0 := by sorry
