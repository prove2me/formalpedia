-- Prove2me | Theorems.hex_bf.hex_36.Thm_ThreeFlow_Inst_delete_good
-- name    : ThreeFlow.Inst.delete_good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:22.58349+00:00
-- url     : https://prove2.me/theorems/bf362b38-da99-5dfd-bdc5-6c7843b1c9dd
-- title:
--   Inst: delete good
-- statement:
--   The Inst construction uses the delete good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L213-L239
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L213-L239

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

theorem ThreeFlow.Inst.delete_good {I : Inst V E} (hI : I.Good) {e : E} {s : ZMod 3} (hs : s ≠ 0)
    (hsD : e ∈ I.M.cut {I.z} → s = I.D e)
    (hc : ∀ A ⊆ I.W, A.Nonempty → A ≠ I.W →
      CutOK (I.d A - chi I.M A e) (I.bs A - ∑ v ∈ A, kappa I.M (fun _ => s) v e)) :
    (I.delete e s).Good := by sorry
