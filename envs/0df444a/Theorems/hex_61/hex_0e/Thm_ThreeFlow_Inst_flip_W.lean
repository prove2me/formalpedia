-- Prove2me | Theorems.hex_61.hex_0e.Thm_ThreeFlow_Inst_flip_W
-- name    : ThreeFlow.Inst.flip_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:35:58.837038+00:00
-- url     : https://prove2.me/theorems/610ea629-ad26-5a02-9ae8-a2e78b3cf73a
-- title:
--   Inst: flip W
-- statement:
--   The Inst construction uses the flip W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L75-L75
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L75-L75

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

theorem ThreeFlow.Inst.flip_W (e : E) : (I.flip e).W = I.W := by sorry
