-- Prove2me | Theorems.hex_bc.hex_99.Thm_ThreeFlow_Inst_solvable_of_absorb
-- name    : ThreeFlow.Inst.solvable_of_absorb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:37:09.534613+00:00
-- url     : https://prove2.me/theorems/bc9972ee-8bbf-58e8-8c9d-195cfaac473c
-- title:
--   Inst: solvable of absorb
-- statement:
--   **Reduction: absorbing a neighbour `x` of the root**, deleting the edges `q1 = x a1` and
--   `q2 = x a2`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L72-L226
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L72-L226

module
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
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

theorem ThreeFlow.Inst.solvable_of_absorb (ih : I.IH) (hI : I.Good) (hR : I.NoTight) {x a1 a2 : V} {q1 q2 : E}
    (hx : x ∈ I.W) (hq12 : q1 ≠ q2) (hq1 : Ends I.M q1 x a1) (hq2 : Ends I.M q2 x a2)
    (ha1 : a1 ∈ I.W) (ha2 : a2 ∈ I.W) (hxa1 : x ≠ a1) (hxa2 : x ≠ a2) (ha12 : a1 ≠ a2)
    (hout : ∀ e ∈ I.M.cut {x}, e ∈ I.M.cut {I.z} → kappa I.M I.D x e = -1)
    (hβx : I.β x = -((I.d {x} : ℕ) : ZMod 3))
    (hdW : I.d (I.W.erase x) = 8) (hbW : I.bs (I.W.erase x) = 0)
    (ha1acc : CutOK (I.d {a1} - 1) (I.β a1 - 1)) (ha2acc : CutOK (I.d {a2} - 1) (I.β a2 - 1))
    (hdang : ∀ B ⊆ I.W.erase x, a1 ∈ B → a2 ∈ B → B ≠ I.W.erase x →
      ¬ ((I.d B = 6 ∧ I.bs B = 0) ∨ (I.d B = 7 ∧ I.bs B = -1))) : I.Solvable := by sorry
