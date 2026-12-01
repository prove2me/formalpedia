-- Prove2me | Theorems.hex_88.hex_37.Thm_P2M_ThreeFlow_Inst_flip___b6a47d8792f4
-- name    : P2M_ThreeFlow_Inst_flip___b6a47d8792f4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:36.725497+00:00
-- url     : https://prove2.me/theorems/88371603-748a-563b-9e92-ac6ca2107b1c
-- title:
--   P2 M Three Flow Inst flip   b6a47d8792f4: P2 M Three Flow Inst flip   b6a47d8792f4
-- statement:
--   The P2 M Three Flow Inst flip   b6a47d8792f4 construction uses the P2 M Three Flow Inst flip   b6a47d8792f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L71-L71
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L71-L71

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

theorem P2M_ThreeFlow_Inst_flip___b6a47d8792f4 (e : E) (v : V) : (I.flip e).β v = I.β v + kappa I.M I.D v e := by sorry

alias «ThreeFlow».«Inst».«flip_β» := P2M_ThreeFlow_Inst_flip___b6a47d8792f4
