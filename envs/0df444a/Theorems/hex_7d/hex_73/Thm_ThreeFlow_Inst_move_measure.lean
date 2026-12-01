-- Prove2me | Theorems.hex_7d.hex_73.Thm_ThreeFlow_Inst_move_measure
-- name    : ThreeFlow.Inst.move_measure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:19:17.033455+00:00
-- url     : https://prove2.me/theorems/7d739b85-469f-5feb-93c3-17b1d7aeda83
-- title:
--   Inst: move measure
-- statement:
--   The Inst construction uses the move measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L274-L285
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L274-L285

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}

theorem ThreeFlow.Inst.move_measure (h : EdgeUV I e u v) (hdef : Deficient (I.d {I.z}) (I.β I.z)) :
    (I.move e u s).measure < I.measure := by sorry
