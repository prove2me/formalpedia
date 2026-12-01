-- Prove2me | Theorems.hex_70.hex_18.Thm_ThreeFlow_Inst_FortyData_measure_lt
-- name    : ThreeFlow.Inst.FortyData.measure_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:09.236752+00:00
-- url     : https://prove2.me/theorems/70183cf5-6af8-5660-98a1-019a926ebaa0
-- title:
--   Forty Data: measure lt
-- statement:
--   The Forty Data construction uses the measure lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L355-L367
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L355-L367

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

theorem ThreeFlow.Inst.FortyData.measure_lt (hI : I.Good) :
    (I.forty u p1 q1 b1 p2 q2 b2).measure < I.measure := by sorry
