-- Prove2me | Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
-- name    : ThreeFlow.Inst.flip_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:31.94116+00:00
-- url     : https://prove2.me/theorems/c17d379a-badf-56e5-b45a-79ecabf2fc9a
-- title:
--   Inst: flip z
-- statement:
--   The Inst construction uses the flip z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L69-L69
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L69-L69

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

theorem ThreeFlow.Inst.flip_z (e : E) : (I.flip e).z = I.z := by sorry

attribute [defeq] ThreeFlow.Inst.flip_z
