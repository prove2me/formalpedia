-- Prove2me | Theorems.hex_54.hex_71.Thm_ThreeFlow_Inst_delete_cuts_of_roomy
-- name    : ThreeFlow.Inst.delete_cuts_of_roomy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:08:21.530166+00:00
-- url     : https://prove2.me/theorems/54717a64-2ec7-5b12-85fb-c4b01668e103
-- title:
--   Inst: delete cuts of roomy
-- statement:
--   The Inst construction uses the delete cuts of roomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L295-L314
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L295-L314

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

theorem ThreeFlow.Inst.delete_cuts_of_roomy {I : Inst V E} (hI : I.Good) (hR : I.NoTight) {e : E} {s : ZMod 3}
    (hs : s ≠ 0)
    (hsing : ∀ u ∈ I.W, Crosses I.M {u} e →
      CutOK (I.d {u} - 1) (I.β u - kappa I.M (fun _ => s) u e)) :
    ∀ A ⊆ I.W, A.Nonempty → A ≠ I.W →
      CutOK (I.d A - chi I.M A e) (I.bs A - ∑ v ∈ A, kappa I.M (fun _ => s) v e) := by sorry
