-- Prove2me | Theorems.hex_88.hex_74.Thm_ThreeFlow_Inst_FortyData_q2_ne_q1
-- name    : ThreeFlow.Inst.FortyData.q2_ne_q1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:45.980379+00:00
-- url     : https://prove2.me/theorems/8874bf55-1a55-584c-a788-dee51fc4b3e7
-- title:
--   Forty Data: q2 ne q1
-- statement:
--   The Forty Data construction uses the q2 ne q1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L140-L140
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L140-L140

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

theorem ThreeFlow.Inst.FortyData.q2_ne_q1 : q2 ≠ q1 := by sorry
