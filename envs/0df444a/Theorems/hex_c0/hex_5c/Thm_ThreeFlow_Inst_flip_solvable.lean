-- Prove2me | Theorems.hex_c0.hex_5c.Thm_ThreeFlow_Inst_flip_solvable
-- name    : ThreeFlow.Inst.flip_solvable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:47.921047+00:00
-- url     : https://prove2.me/theorems/c05ca45b-8c23-5bbe-a539-57c31d7a8014
-- title:
--   Inst: flip solvable
-- statement:
--   The Inst construction uses the flip solvable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L103-L122
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L103-L122

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.flip_solvable {e : E} (he : e ∈ I.M.cut {I.z}) (h : (I.flip e).Solvable) : I.Solvable := by sorry
