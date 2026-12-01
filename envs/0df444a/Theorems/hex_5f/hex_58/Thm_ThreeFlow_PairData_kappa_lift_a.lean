-- Prove2me | Theorems.hex_5f.hex_58.Thm_ThreeFlow_PairData_kappa_lift_a
-- name    : ThreeFlow.PairData.kappa_lift_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:48.273689+00:00
-- url     : https://prove2.me/theorems/5f581037-f2e6-504f-acf7-c572e848cc09
-- title:
--   Pair Data: kappa lift a
-- statement:
--   The Pair Data construction uses the kappa lift a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L117-L122
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L117-L122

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

theorem ThreeFlow.PairData.kappa_lift_a (h : PairData M u p q a b) (g : E → ZMod 3) :
    kappa (liftPair M u p q b) g a p = kappa M g a p := by sorry
