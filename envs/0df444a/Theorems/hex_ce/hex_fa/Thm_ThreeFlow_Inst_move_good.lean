-- Prove2me | Theorems.hex_ce.hex_fa.Thm_ThreeFlow_Inst_move_good
-- name    : ThreeFlow.Inst.move_good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:19:16.58379+00:00
-- url     : https://prove2.me/theorems/cefa689c-73bd-5ff1-822d-7a65fe06504b
-- title:
--   Inst: move good
-- statement:
--   The Inst construction uses the move good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L144-L272
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L144-L272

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

theorem ThreeFlow.Inst.move_good (hI : I.Good) (hR : I.NoTight) (h : EdgeUV I e u v) (hs : s ≠ 0)
    (hdef : Deficient (I.d {I.z}) (I.β I.z))
    (hu : CutOK (I.d {u} - 1) (I.β u - kappa I.M (fun _ => s) u e)) :
    (I.move e u s).Good := by sorry
