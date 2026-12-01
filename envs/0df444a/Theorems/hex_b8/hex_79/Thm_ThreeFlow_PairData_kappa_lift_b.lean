-- Prove2me | Theorems.hex_b8.hex_79.Thm_ThreeFlow_PairData_kappa_lift_b
-- name    : ThreeFlow.PairData.kappa_lift_b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:47.582782+00:00
-- url     : https://prove2.me/theorems/b8795b6d-3487-5d1c-8284-1cb1f3b33dc2
-- title:
--   Pair Data: kappa lift b
-- statement:
--   The Pair Data construction uses the kappa lift b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L110-L115
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L110-L115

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

theorem ThreeFlow.PairData.kappa_lift_b (h : PairData M u p q a b) (g : E → ZMod 3) :
    kappa (liftPair M u p q b) g b p = kappa M g u p := by sorry
