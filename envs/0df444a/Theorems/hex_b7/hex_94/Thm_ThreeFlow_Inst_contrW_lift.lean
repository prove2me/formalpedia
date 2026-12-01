-- Prove2me | Theorems.hex_b7.hex_94.Thm_ThreeFlow_Inst_contrW_lift
-- name    : ThreeFlow.Inst.contrW_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:12:37.508747+00:00
-- url     : https://prove2.me/theorems/b7942988-7a2d-55fd-a971-8acc2f9dffc8
-- title:
--   Inst: contr W lift
-- statement:
--   A solution of the contraction gives a partial solution of `I`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L364-L383
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L364-L383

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
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}

theorem ThreeFlow.Inst.contrW_lift (ha : a ∈ A) (hAW : A ⊆ I.W) {f : E → ZMod 3}
    (hf : (I.contrW A a).Solvable' f) :
    (∀ e ∈ I.M.act, ¬ Inside I.M A e → f e ≠ 0) ∧ (∀ e ∈ I.M.cut {I.z}, f e = I.D e) ∧
      (∀ v, v ∉ A → I.M.bd f v = I.β v) ∧ ∑ v ∈ A, I.M.bd f v = I.bs A := by sorry
