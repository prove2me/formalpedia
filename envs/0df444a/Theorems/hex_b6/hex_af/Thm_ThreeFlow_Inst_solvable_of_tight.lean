-- Prove2me | Theorems.hex_b6.hex_af.Thm_ThreeFlow_Inst_solvable_of_tight
-- name    : ThreeFlow.Inst.solvable_of_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:16:13.166891+00:00
-- url     : https://prove2.me/theorems/b6af3d93-c9d5-5d0e-a7e2-6dadbcf38c46
-- title:
--   Inst: solvable of tight
-- statement:
--   **Reduction: splitting along a tight set.**
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L240-L249
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L240-L249

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst

theorem ThreeFlow.Inst.solvable_of_tight {I : Inst V E} (ih : I.IH) (hI : I.Good) {A : Finset V}
    (hAW : A ⊆ I.W) (h2 : 2 ≤ A.card) (hne : A ≠ I.W) (htight : RootOK (I.d A) (-I.bs A)) :
    I.Solvable := by sorry
