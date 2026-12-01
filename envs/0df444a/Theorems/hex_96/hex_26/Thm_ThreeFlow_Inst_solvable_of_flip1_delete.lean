-- Prove2me | Theorems.hex_96.hex_26.Thm_ThreeFlow_Inst_solvable_of_flip1_delete
-- name    : ThreeFlow.Inst.solvable_of_flip1_delete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:36:11.035025+00:00
-- url     : https://prove2.me/theorems/96267753-52df-5899-8f20-96b939385152
-- title:
--   Inst: solvable of flip1 delete
-- statement:
--   **Reduction: reversing one root edge at `x` and deleting an edge `xv` leaving `x`**, valid
--   when no set containing `x` but not `v` has `d = 6` and boundary zero.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L225-L278
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L225-L278

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.solvable_of_flip1_delete (ih : I.IH) (hI : I.Good) (hR : I.NoTight)
    (hd5 : I.d {I.z} ≤ 5) {x v : V} (hx : x ∈ I.W) (hv : v ∈ I.W) (hxv : x ≠ v)
    {e1 q : E} (he1 : Ends I.M e1 x I.z) (hk1 : kappa I.M I.D x e1 = -1) (hq : Ends I.M q x v)
    (hxacc : CutOK (I.d {x} - 1) (I.β x)) (hvacc : CutOK (I.d {v} - 1) (I.β v - 1))
    (hdang : ∀ A ⊆ I.W, x ∈ A → v ∉ A → 2 ≤ A.card → A ≠ I.W → ¬ (I.d A = 6 ∧ I.bs A = 0)) :
    I.Solvable := by sorry
