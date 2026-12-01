-- Prove2me | Theorems.hex_ba.hex_db.Thm_ThreeFlow_Inst_outVal_ne_of_cut
-- name    : ThreeFlow.Inst.outVal_ne_of_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:35:41.547945+00:00
-- url     : https://prove2.me/theorems/badb22da-6e9b-5ba5-8167-7ad8bf93ccaa
-- title:
--   Inst: out Val ne of cut
-- statement:
--   The Inst construction uses the out Val ne of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L63-L64
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L63-L64

module
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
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

theorem ThreeFlow.Inst.outVal_ne_of_cut {M : MG V E} {x : V} {e : E} (h : e ∈ M.cut {x}) : outVal M x e ≠ 0 := by sorry
