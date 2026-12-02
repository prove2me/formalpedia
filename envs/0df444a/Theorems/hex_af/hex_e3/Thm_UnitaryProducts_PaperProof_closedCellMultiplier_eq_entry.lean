-- Prove2me | Theorems.hex_af.hex_e3.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_eq_entry
-- name    : UnitaryProducts.PaperProof.closedCellMultiplier_eq_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:37.091175+00:00
-- url     : https://prove2.me/theorems/afe32ae9-d37d-56db-8af3-72931cc8a69e
-- title:
--   Paper Proof: closed Cell Multiplier eq entry
-- statement:
--   The closed scalar formula equals any solution with the prescribed left
--   endpoint. This identifies the matrix corrector with the closed formula.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L131-L159
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L131-L159

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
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

theorem UnitaryProducts.PaperProof.closedCellMultiplier_eq_entry {x : ℝ} (hx : |x| < 2 * π) (a : ℂ)
    (y : ℝ → ℂ) (hy : ∀ t : ℝ, HasDerivAt y ((t : ℂ)*a-I*x*y t) t)
    (hi : y (-1/2) = (frameMult x : ℂ)*a) (τ : ℝ) :
    y τ = closedCellMultiplier τ x * a := by sorry
