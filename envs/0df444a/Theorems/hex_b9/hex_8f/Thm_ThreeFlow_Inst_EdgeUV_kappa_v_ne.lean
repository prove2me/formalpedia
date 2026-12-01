-- Prove2me | Theorems.hex_b9.hex_8f.Thm_ThreeFlow_Inst_EdgeUV_kappa_v_ne
-- name    : ThreeFlow.Inst.EdgeUV.kappa_v_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:19:46.312887+00:00
-- url     : https://prove2.me/theorems/b98f5eca-1acd-5c73-a856-89dce7855845
-- title:
--   Edge UV: kappa v ne
-- statement:
--   The Edge UV construction uses the kappa v ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L122-L124
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L122-L124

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

theorem ThreeFlow.Inst.EdgeUV.kappa_v_ne (h : EdgeUV I e u v) (hs : s ≠ 0) : kappa I.M (fun _ => s) v e ≠ 0 := by sorry
