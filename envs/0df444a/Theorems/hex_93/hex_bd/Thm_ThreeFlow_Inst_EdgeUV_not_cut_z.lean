-- Prove2me | Theorems.hex_93.hex_bd.Thm_ThreeFlow_Inst_EdgeUV_not_cut_z
-- name    : ThreeFlow.Inst.EdgeUV.not_cut_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:18:55.727626+00:00
-- url     : https://prove2.me/theorems/93bd9aab-f9e2-5cba-b3ff-92a12623a565
-- title:
--   Edge UV: not cut z
-- statement:
--   The Edge UV construction uses the not cut z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L126-L128
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L126-L128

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

theorem ThreeFlow.Inst.EdgeUV.not_cut_z (h : EdgeUV I e u v) : e ∉ I.M.cut {I.z} := by sorry
