-- Prove2me | Theorems.hex_49.hex_5a.Thm_ThreeFlow_Inst_flip_D
-- name    : ThreeFlow.Inst.flip_D
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:36.67796+00:00
-- url     : https://prove2.me/theorems/495a59cb-c9a7-5521-be8e-37be3acd4031
-- title:
--   Inst: flip D
-- statement:
--   The Inst construction uses the flip D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L73-L73
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L73-L73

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

theorem ThreeFlow.Inst.flip_D (e : E) : (I.flip e).D = Function.update I.D e (-I.D e) := by sorry
