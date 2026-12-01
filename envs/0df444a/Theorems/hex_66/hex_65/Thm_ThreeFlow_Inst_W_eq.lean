-- Prove2me | Theorems.hex_66.hex_65.Thm_ThreeFlow_Inst_W_eq
-- name    : ThreeFlow.Inst.W_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:08:34.60844+00:00
-- url     : https://prove2.me/theorems/6665ed3e-5c8d-52c5-805a-3d662bc2d680
-- title:
--   Inst: W eq
-- statement:
--   The Inst construction uses the W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L111-L111
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L111-L111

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

theorem ThreeFlow.Inst.W_eq (I : Inst V E) : I.W = I.S.erase I.z := by sorry
