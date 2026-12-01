-- Prove2me | Theorems.hex_72.hex_ab.Thm_ThreeFlow_Inst_FortyData_d_z
-- name    : ThreeFlow.Inst.FortyData.d_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:08.842282+00:00
-- url     : https://prove2.me/theorems/72ab0948-496b-5c41-8dc7-399e32379d9f
-- title:
--   Forty Data: d z
-- statement:
--   The Forty Data construction uses the d z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L165-L181
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L165-L181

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

theorem ThreeFlow.Inst.FortyData.d_z : (I.forty u p1 q1 b1 p2 q2 b2).d {I.z} = I.d {I.z} := by sorry
