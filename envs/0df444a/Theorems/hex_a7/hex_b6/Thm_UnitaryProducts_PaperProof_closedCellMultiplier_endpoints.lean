-- Prove2me | Theorems.hex_a7.hex_b6.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_endpoints
-- name    : UnitaryProducts.PaperProof.closedCellMultiplier_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:20:41.259577+00:00
-- url     : https://prove2.me/theorems/a7b61704-4638-538d-a2bf-7e5648f0489c
-- title:
--   Paper Proof: closed Cell Multiplier endpoints
-- statement:
--   Both endpoint values of the closed form are the multiplier N.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L54-L62
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L54-L62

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

theorem UnitaryProducts.PaperProof.closedCellMultiplier_endpoints {x : ℝ} (hx : |x| < 2 * π) :
    closedCellMultiplier (1 / 2) x = (frameMult x : ℂ) ∧
      closedCellMultiplier (-1 / 2) x = (frameMult x : ℂ) := by sorry
