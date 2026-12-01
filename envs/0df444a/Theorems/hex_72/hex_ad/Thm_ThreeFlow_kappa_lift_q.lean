-- Prove2me | Theorems.hex_72.hex_ad.Thm_ThreeFlow_kappa_lift_q
-- name    : ThreeFlow.kappa_lift_q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:49.348089+00:00
-- url     : https://prove2.me/theorems/72ad122c-8245-5d97-a1b7-591c917dd403
-- title:
--   Three Flow: kappa lift q
-- statement:
--   The Three Flow construction uses the kappa lift q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L124-L125
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L124-L125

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

theorem ThreeFlow.kappa_lift_q (g : E → ZMod 3) (x : V) : kappa (liftPair M u p q b) g x q = 0 := by sorry
