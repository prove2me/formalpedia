-- Prove2me | Theorems.hex_78.hex_28.Thm_ThreeFlow_Inst_bs_singleton
-- name    : ThreeFlow.Inst.bs_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:44.317602+00:00
-- url     : https://prove2.me/theorems/78285f1c-ca5d-5a78-850b-61aa60f204f3
-- title:
--   Inst: bs singleton
-- statement:
--   The Inst construction uses the bs singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L98-L98
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L98-L98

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

theorem ThreeFlow.Inst.bs_singleton (I : Inst V E) (w : V) : I.bs {w} = I.β w := by sorry
