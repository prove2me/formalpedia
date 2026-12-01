-- Prove2me | Theorems.hex_d2.hex_4b.Thm_ThreeFlow_Inst_FortyData_p2_mem_act
-- name    : ThreeFlow.Inst.FortyData.p2_mem_act
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:55.258391+00:00
-- url     : https://prove2.me/theorems/d24b1eab-2662-5ba0-98b6-8770bc25ab8e
-- title:
--   Forty Data: p2 mem act
-- statement:
--   The Forty Data construction uses the p2 mem act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L196-L196
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L196-L196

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

theorem ThreeFlow.Inst.FortyData.p2_mem_act : p2 ∈ (I.forty u p1 q1 b1 p2 q2 b2).M.act := by sorry
