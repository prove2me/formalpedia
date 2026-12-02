-- Prove2me | Theorems.hex_d2.hex_19.Thm_UnitaryProducts_PaperProof_neg_closedCellMultiplier_center_partialFractions
-- name    : UnitaryProducts.PaperProof.neg_closedCellMultiplier_center_partialFractions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:30:33.885537+00:00
-- url     : https://prove2.me/theorems/d2197bcf-77c2-5ef9-9d0f-57b61642d849
-- title:
--   Paper Proof: neg closed Cell Multiplier center partial Fractions
-- statement:
--   The scalar sign calculation in Lemma A.1 starts from the alternating
--   cosecant partial fractions of the negative center multiplier.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellConstruction.lean#L33-L39
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellConstruction.lean#L33-L39

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.neg_closedCellMultiplier_center_partialFractions {x : ℝ} (hx : |x| < 2 * π) :
    -(closedCellMultiplier 0 x).re = ∑' m : ℕ, (-1 : ℝ) ^ m *
      (2 / (4 * π ^ 2 * (m + 1 : ℝ) ^ 2 - x ^ 2)) := by sorry
