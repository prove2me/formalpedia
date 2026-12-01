-- Prove2me | Theorems.hex_5f.hex_eb.Thm_ThreeFlow_PairData_bd_lift_eq
-- name    : ThreeFlow.PairData.bd_lift_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:35.7048+00:00
-- url     : https://prove2.me/theorems/5feb294b-ce2e-56cf-b44e-012b2eb4870c
-- title:
--   Pair Data: bd lift eq
-- statement:
--   The Pair Data construction uses the bd lift eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L96-L101
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L96-L101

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
variable {M : MG V E} {u a b x y : V} {p q e : E}

theorem ThreeFlow.PairData.bd_lift_eq (h : PairData M u p q a b) (f : E → ZMod 3) {v : V} (hvu : v ≠ u)
    (hvb : v ≠ b) : (liftPair M u p q b).bd f v = M.bd f v := by sorry
