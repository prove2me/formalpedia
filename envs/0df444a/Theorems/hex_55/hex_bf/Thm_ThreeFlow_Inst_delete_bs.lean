-- Prove2me | Theorems.hex_55.hex_bf.Thm_ThreeFlow_Inst_delete_bs
-- name    : ThreeFlow.Inst.delete_bs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:08:15.744162+00:00
-- url     : https://prove2.me/theorems/55bfa289-b572-506d-a6ad-a3485b7e23a3
-- title:
--   Inst: delete bs
-- statement:
--   The Inst construction uses the delete bs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L203-L205
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L203-L205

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

theorem ThreeFlow.Inst.delete_bs (I : Inst V E) (e : E) (s : ZMod 3) (A : Finset V) :
    (I.delete e s).bs A = I.bs A - ∑ v ∈ A, kappa I.M (fun _ => s) v e := by sorry
