-- Prove2me | Theorems.hex_73.hex_19.Thm_ThreeFlow_Inst_EdgeUV_kappa_z
-- name    : ThreeFlow.Inst.EdgeUV.kappa_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:18:55.69866+00:00
-- url     : https://prove2.me/theorems/7319010a-1d64-5475-b8aa-4a9dd6063965
-- title:
--   Edge UV: kappa z
-- statement:
--   The Edge UV construction uses the kappa z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L102-L106
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L102-L106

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

theorem ThreeFlow.Inst.EdgeUV.kappa_z (h : EdgeUV I e u v) (g : E → ZMod 3) :
    kappa (moveEnd I.M e u I.z) g I.z e = kappa I.M g u e := by sorry
