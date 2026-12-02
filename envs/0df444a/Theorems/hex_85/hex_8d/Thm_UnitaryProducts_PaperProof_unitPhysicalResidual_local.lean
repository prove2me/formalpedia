-- Prove2me | Theorems.hex_85.hex_8d.Thm_UnitaryProducts_PaperProof_unitPhysicalResidual_local
-- name    : UnitaryProducts.PaperProof.unitPhysicalResidual_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:43.476865+00:00
-- url     : https://prove2.me/theorems/858d5142-1c1e-55af-b4c8-b384b2a5fbf3
-- title:
--   Paper Proof: unit Physical Residual local
-- statement:
--   Equation (4.2) in physical time, for the periodic piece at the rounded sample.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L595-L611
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L595-L611

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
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
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace

theorem UnitaryProducts.PaperProof.unitPhysicalResidual_local {T : ℕ} (hT : 0 < T) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hc : ContinuousOn Hd (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let j : ℤ := clock t
    let τ := t - j
    let K := fun σ : ℝ ↦ H (((j : ℝ) + σ) / T)
    let Kd := fun σ : ℝ ↦ (1 / T : ℝ) • Hd (((j : ℝ) + σ) / T)
    unitPhysicalResidual T H Hd hH t =
      (∫ σ in (0 : ℝ)..τ, Kd σ - Kd 0) -
        I • ((K τ - K 0) * allSampleCorrectorFamily T T H Hd hH j τ) := by sorry
