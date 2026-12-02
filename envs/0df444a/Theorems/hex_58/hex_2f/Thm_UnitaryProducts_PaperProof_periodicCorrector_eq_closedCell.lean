-- Prove2me | Theorems.hex_58.hex_2f.Thm_UnitaryProducts_PaperProof_periodicCorrector_eq_closedCell
-- name    : UnitaryProducts.PaperProof.periodicCorrector_eq_closedCell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:17.30612+00:00
-- url     : https://prove2.me/theorems/582fae36-4ae8-5154-a932-d8967015591b
-- title:
--   Paper Proof: periodic Corrector eq closed Cell
-- statement:
--   The matrix corrector is exactly `yτ(ad Ω)(D)`, by its scalar entries.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L162-L182
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean#L162-L182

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

theorem UnitaryProducts.PaperProof.periodicCorrector_eq_closedCell {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (hw : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| < 2 * π) (D : 𝕄) (τ : ℝ) :
    (periodicCorrectorData Ω hΩ D).2.2 τ =
      complexSpectralMultiplier Ω hΩ (closedCellMultiplier τ) D := by sorry
