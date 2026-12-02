-- Prove2me | Theorems.hex_62.hex_cd.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_eq_solution
-- name    : UnitaryProducts.PaperProof.closedCellMultiplier_eq_solution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:23:30.043024+00:00
-- url     : https://prove2.me/theorems/62cd1321-8064-59de-9b87-5f2a476ffe8d
-- title:
--   Paper Proof: closed Cell Multiplier eq solution
-- statement:
--   Away from zero, the displayed formula is the scalar particular solution with
--   its periodic integration constant, as computed in `corrector_entry_solutions`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L31-L38
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L31-L38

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

theorem UnitaryProducts.PaperProof.closedCellMultiplier_eq_solution {x : ℝ} (hx : x ≠ 0) (τ : ℝ) :
    closedCellMultiplier τ x =
      (1 / (x : ℂ)^2 - I * τ / x) * 1 +
        (-1 / (2 * x * Real.sin (x / 2))) * Complex.exp (-(I * τ * x)) := by sorry
