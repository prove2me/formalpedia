-- Prove2me | Theorems.hex_82.hex_6c.Thm_ThreeFlow_Inst_FortyData_q2_ne_p1
-- name    : ThreeFlow.Inst.FortyData.q2_ne_p1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:29:33.9439+00:00
-- url     : https://prove2.me/theorems/826c6d43-5ce6-585e-9303-cea18ddd2d48
-- title:
--   Forty Data: q2 ne p1
-- statement:
--   The Forty Data construction uses the q2 ne p1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L148-L152
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L148-L152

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
open ThreeFlow.Inst
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
open ThreeFlow.Inst.FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF

theorem ThreeFlow.Inst.FortyData.q2_ne_p1 : q2 ≠ p1 := by sorry
