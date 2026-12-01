-- Prove2me | Theorems.hex_b9.hex_a3.Thm_ThreeFlow_PairData_bd_liftVal
-- name    : ThreeFlow.PairData.bd_liftVal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:23:05.229753+00:00
-- url     : https://prove2.me/theorems/b9a31c4a-9f39-5be2-aac8-3efc8ff2012d
-- title:
--   Pair Data: bd lift Val
-- statement:
--   Lifting preserves net inflows.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L182-L193
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L182-L193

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

theorem ThreeFlow.PairData.bd_liftVal (h : PairData M u p q a b) (f' : E → ZMod 3) :
    M.bd (liftVal M u p q b f') = (liftPair M u p q b).bd f' := by sorry
