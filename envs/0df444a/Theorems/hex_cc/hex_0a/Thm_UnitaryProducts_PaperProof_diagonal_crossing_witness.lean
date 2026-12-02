-- Prove2me | Theorems.hex_cc.hex_0a.Thm_UnitaryProducts_PaperProof_diagonal_crossing_witness
-- name    : UnitaryProducts.PaperProof.diagonal_crossing_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:32:32.48116+00:00
-- url     : https://prove2.me/theorems/cc0a6770-c0d3-5e0f-8f03-27714fcc67fc
-- title:
--   Paper Proof: diagonal crossing witness
-- statement:
--   Section 5's opening to the crossing example: two diagonal eigenvalues cross
--   while their rank-one coordinate projectors extend continuously through the crossing.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L177-L203
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L177-L203

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.diagonal_crossing_witness :
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let H : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ (s - 1 / 2) • Matrix.diagonal ![1, -1]
    Continuous H ∧ Continuous (fun _ : ℝ ↦ P) ∧ IsStarProjection P ∧
      (∀ s, (H s).IsHermitian ∧ Commute (H s) P ∧
        H s * P = (s - 1 / 2) • P ∧
        H s * (1 - P) = -(s - 1 / 2) • (1 - P)) ∧ H (1 / 2) = 0 := by sorry
