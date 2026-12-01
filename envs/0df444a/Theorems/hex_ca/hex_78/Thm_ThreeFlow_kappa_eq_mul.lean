-- Prove2me | Theorems.hex_ca.hex_78.Thm_ThreeFlow_kappa_eq_mul
-- name    : ThreeFlow.kappa_eq_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:13:46.921431+00:00
-- url     : https://prove2.me/theorems/ca78f35b-fbbf-5e7f-858d-fdfc049fd04e
-- title:
--   Three Flow: kappa eq mul
-- statement:
--   The Three Flow construction uses the kappa eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L37-L40
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L37-L40

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.kappa_eq_mul (M : MG V E) (g : E → ZMod 3) (v : V) (e : E) :
    kappa M g v e = kappa M (fun _ => 1) v e * g e := by sorry
