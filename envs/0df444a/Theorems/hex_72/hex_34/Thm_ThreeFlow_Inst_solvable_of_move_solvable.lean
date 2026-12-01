-- Prove2me | Theorems.hex_72.hex_34.Thm_ThreeFlow_Inst_solvable_of_move_solvable
-- name    : ThreeFlow.Inst.solvable_of_move_solvable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:19:17.447009+00:00
-- url     : https://prove2.me/theorems/7234a874-0c83-598c-ab9c-1fdfa8587a4d
-- title:
--   Inst: solvable of move solvable
-- statement:
--   The Inst construction uses the solvable of move solvable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L287-L311
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L287-L311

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

theorem ThreeFlow.Inst.solvable_of_move_solvable (h : EdgeUV I e u v) (hsol : (I.move e u s).Solvable) :
    I.Solvable := by sorry
