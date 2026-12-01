-- Prove2me | Theorems.hex_c7.hex_e9.Thm_ThreeFlow_Inst_exists_fortyData_of_pairs
-- name    : ThreeFlow.Inst.exists_fortyData_of_pairs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:32.588477+00:00
-- url     : https://prove2.me/theorems/c7e9b57e-7d16-5768-8b12-f20df2182f28
-- title:
--   Inst: exists forty Data of pairs
-- statement:
--   The Inst construction uses the exists forty Data of pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L534-L551
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L534-L551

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

theorem ThreeFlow.Inst.exists_fortyData_of_pairs (hI : I.Good) (hdig : I.NoDigon) {u : V} (hu : u ∈ I.W)
    {x1 y1 x2 y2 : E} (hx1 : x1 ∈ I.M.cut {u}) (hy1 : y1 ∈ I.M.cut {u})
    (hx2 : x2 ∈ I.M.cut {u}) (hy2 : y2 ∈ I.M.cut {u})
    (d1 : x1 ≠ y1) (d2 : x1 ≠ x2) (d3 : x1 ≠ y2) (d4 : y1 ≠ x2) (d5 : y1 ≠ y2) (d6 : x2 ≠ y2)
    (hcov : ∀ e ∈ I.M.cut {u}, e = x1 ∨ e = y1 ∨ e = x2 ∨ e = y2)
    (hR1 : ¬ (other I.M u x1 = I.z ∧ other I.M u y1 = I.z))
    (hR2 : ¬ (other I.M u x2 = I.z ∧ other I.M u y2 = I.z)) :
    ∃ p1 q1 a1 b1 p2 q2 a2 b2, FortyData I u p1 q1 a1 b1 p2 q2 a2 b2 := by sorry
