-- Prove2me | Theorems.hex_9a.hex_5a.Thm_ThreeFlow_Inst_ne_W_of_not_mem
-- name    : ThreeFlow.Inst.ne_W_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:44.858329+00:00
-- url     : https://prove2.me/theorems/9a5a1184-6b65-5073-bcc1-6bfd5c818843
-- title:
--   Inst: ne W of not mem
-- statement:
--   The Inst construction uses the ne W of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L105-L106
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L105-L106

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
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

theorem ThreeFlow.Inst.ne_W_of_not_mem {x : V} (hx : x ∈ I.W) {Y : Finset V} (hxY : x ∉ Y) : Y ≠ I.W := by sorry
