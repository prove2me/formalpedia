-- Prove2me | Theorems.hex_c0.hex_48.Thm_ThreeFlow_Inst_solvable_of_forty
-- name    : ThreeFlow.Inst.solvable_of_forty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:35:55.924531+00:00
-- url     : https://prove2.me/theorems/c048b448-6f23-5429-b8c6-4079a3c73f34
-- title:
--   Inst: solvable of forty
-- statement:
--   **Reduction: splitting off a `(4, 0)`-vertex.**
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L604-L608
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L604-L608

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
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

theorem ThreeFlow.Inst.solvable_of_forty (ih : I.IH) (hI : I.Good) (hR : I.NoTight) (hloop : I.NoLoop)
    (hdig : I.NoDigon) (hW2 : 2 ≤ I.W.card) {u : V} (hu : u ∈ I.W) (h4 : I.d {u} = 4)
    (hβ : I.β u = 0) : I.Solvable := by sorry
