-- Prove2me | Theorems.hex_9a.hex_e8.Thm_ThreeFlow_Inst_solvable_of_delete_roomy
-- name    : ThreeFlow.Inst.solvable_of_delete_roomy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:09:55.608607+00:00
-- url     : https://prove2.me/theorems/9ae804f0-4f4d-502e-9bc1-82fbc28d13c9
-- title:
--   Inst: solvable of delete roomy
-- statement:
--   **Reduction: deleting an edge** whose value is accepted by its ends.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L317-L322
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L317-L322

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

theorem ThreeFlow.Inst.solvable_of_delete_roomy {I : Inst V E} (ih : I.IH) (hI : I.Good) (hR : I.NoTight)
    {e : E} (he : e ∈ I.M.act) {s : ZMod 3} (hs : s ≠ 0) (hsD : e ∈ I.M.cut {I.z} → s = I.D e)
    (hsing : ∀ u ∈ I.W, Crosses I.M {u} e →
      CutOK (I.d {u} - 1) (I.β u - kappa I.M (fun _ => s) u e)) : I.Solvable := by sorry
