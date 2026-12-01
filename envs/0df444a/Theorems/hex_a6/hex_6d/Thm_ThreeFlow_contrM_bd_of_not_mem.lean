-- Prove2me | Theorems.hex_a6.hex_6d.Thm_ThreeFlow_contrM_bd_of_not_mem
-- name    : ThreeFlow.contrM_bd_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:14.480307+00:00
-- url     : https://prove2.me/theorems/a66d3fd5-693c-52ac-9904-489d294abecc
-- title:
--   Three Flow: contr M bd of not mem
-- statement:
--   The Three Flow construction uses the contr M bd of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L47-L68
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L47-L68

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
variable (M : MG V E) {A : Finset V} {a : V}

theorem ThreeFlow.contrM_bd_of_not_mem (ha : a ∈ A) (g : E → ZMod 3) {v : V} (hv : v ∉ A) :
    (contrM M A a).bd g v = M.bd g v := by sorry
