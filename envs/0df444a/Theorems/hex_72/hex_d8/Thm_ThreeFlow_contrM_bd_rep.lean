-- Prove2me | Theorems.hex_72.hex_d8.Thm_ThreeFlow_contrM_bd_rep
-- name    : ThreeFlow.contrM_bd_rep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:35.827898+00:00
-- url     : https://prove2.me/theorems/72d846dd-8680-5e26-9add-f837a264adea
-- title:
--   Three Flow: contr M bd rep
-- statement:
--   The Three Flow construction uses the contr M bd rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L70-L84
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L70-L84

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

theorem ThreeFlow.contrM_bd_rep (ha : a ∈ A) (g : E → ZMod 3) :
    (contrM M A a).bd g a = ∑ v ∈ A, M.bd g v := by sorry
