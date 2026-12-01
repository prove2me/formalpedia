-- Prove2me | Theorems.hex_7e.hex_a9.Thm_ThreeFlow_Inst_kappa_outVal_of_cut
-- name    : ThreeFlow.Inst.kappa_outVal_of_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:35:43.243983+00:00
-- url     : https://prove2.me/theorems/7ea93b85-fe4e-5ae5-8c3b-7d4bd336d4b7
-- title:
--   Inst: kappa out Val of cut
-- statement:
--   The Inst construction uses the kappa out Val of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L66-L68
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L66-L68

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

theorem ThreeFlow.Inst.kappa_outVal_of_cut {M : MG V E} {x : V} {e : E} (h : e ∈ M.cut {x}) :
    kappa M (fun _ => outVal M x e) x e = -1 := by sorry
