-- Prove2me | Theorems.hex_7f.hex_47.Thm_ThreeFlow_kappa_eq_zero_of_not_mem
-- name    : ThreeFlow.kappa_eq_zero_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:44.840867+00:00
-- url     : https://prove2.me/theorems/7f476754-7ec6-5676-94c2-61b3e7352185
-- title:
--   Three Flow: kappa eq zero of not mem
-- statement:
--   The Three Flow construction uses the kappa eq zero of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L74-L83
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L74-L83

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

theorem ThreeFlow.kappa_eq_zero_of_not_mem {M : MG V E} {S : Finset V}
    (hS : ∀ e ∈ M.act, M.src e ∈ S ∧ M.tgt e ∈ S) {g : E → ZMod 3} {v : V} (hv : v ∉ S)
    (e : E) : kappa M g v e = 0 := by sorry
