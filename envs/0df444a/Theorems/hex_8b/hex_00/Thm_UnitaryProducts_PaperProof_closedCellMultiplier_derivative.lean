-- Prove2me | Theorems.hex_8b.hex_00.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_derivative
-- name    : UnitaryProducts.PaperProof.closedCellMultiplier_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:43.19457+00:00
-- url     : https://prove2.me/theorems/8b004aaa-e38c-5328-b518-00f976fc41a5
-- title:
--   Paper Proof: closed Cell Multiplier derivative
-- statement:
--   Differentiation of the closed form gives the scalar corrector equation,
--   including its prescribed value at zero frequency.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L42-L51
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L42-L51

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

theorem UnitaryProducts.PaperProof.closedCellMultiplier_derivative (x τ : ℝ) :
    HasDerivAt (fun t ↦ closedCellMultiplier t x)
      ((τ : ℂ) - I * x * closedCellMultiplier τ x) τ := by sorry
