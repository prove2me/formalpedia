-- Prove2me | Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
-- name    : ThreeFlow.Inst.flip_M
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:14.237813+00:00
-- url     : https://prove2.me/theorems/ad83ffd4-a6f5-5dbf-8c29-cb094903e70c
-- title:
--   Inst: flip M
-- statement:
--   The Inst construction uses the flip M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L67-L67
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L67-L67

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

theorem ThreeFlow.Inst.flip_M (e : E) : (I.flip e).M = I.M := by sorry

attribute [defeq] ThreeFlow.Inst.flip_M
