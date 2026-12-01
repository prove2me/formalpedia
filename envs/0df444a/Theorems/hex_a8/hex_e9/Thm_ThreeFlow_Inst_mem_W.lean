-- Prove2me | Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
-- name    : ThreeFlow.Inst.mem_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:59.964334+00:00
-- url     : https://prove2.me/theorems/a8e9fa19-b84e-5b7f-932f-df4d5d25b195
-- title:
--   Inst: mem W
-- statement:
--   The Inst construction uses the mem W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L113-L113
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L113-L113

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst

theorem ThreeFlow.Inst.mem_W {I : Inst V E} {v : V} : v ∈ I.W ↔ v ≠ I.z ∧ v ∈ I.S := by sorry
