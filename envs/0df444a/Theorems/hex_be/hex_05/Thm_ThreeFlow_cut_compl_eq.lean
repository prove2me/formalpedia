-- Prove2me | Theorems.hex_be.hex_05.Thm_ThreeFlow_cut_compl_eq
-- name    : ThreeFlow.cut_compl_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:12:04.963553+00:00
-- url     : https://prove2.me/theorems/be05dc20-12c6-56d7-9dae-e8dc011394a7
-- title:
--   Three Flow: cut compl eq
-- statement:
--   Cuts are symmetric with respect to complements inside the live vertices.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L138-L152
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L138-L152

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.cut_compl_eq {M : MG V E} {S : Finset V} (hS : ∀ e ∈ M.act, M.src e ∈ S ∧ M.tgt e ∈ S)
    (A : Finset V) : M.cut (S \ A) = M.cut (A ∩ S) := by sorry
