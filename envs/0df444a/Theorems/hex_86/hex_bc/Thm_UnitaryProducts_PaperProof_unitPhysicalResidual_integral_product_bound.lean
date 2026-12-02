-- Prove2me | Theorems.hex_86.hex_bc.Thm_UnitaryProducts_PaperProof_unitPhysicalResidual_integral_product_bound
-- name    : UnitaryProducts.PaperProof.unitPhysicalResidual_integral_product_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:45.121023+00:00
-- url     : https://prove2.me/theorems/86bc6ce8-478a-50d2-9a1d-c241b8ff44b6
-- title:
--   Paper Proof: unit Physical Residual integral product bound
-- statement:
--   Theorem 4.2's third-line integrand: triangle inequality and the product norm
--   bound applied to the explicit physical-time residual integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L636-L647
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L636-L647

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

theorem UnitaryProducts.PaperProof.unitPhysicalResidual_integral_product_bound {T : ℕ} (hT : 0 < T)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hc : ContinuousOn Hd (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖unitPhysicalResidual T H Hd hH t‖ ≤
      ‖∫ σ in (clock t : ℝ)..t, (1 / T : ℝ) • Hd (σ / T) -
        (1 / T : ℝ) • Hd ((clock t : ℝ) / T)‖ +
      ‖H (t / T) - H ((clock t : ℝ) / T)‖ *
        ‖allSampleCorrectorFamily T T H Hd hH (clock t) (t - clock t)‖ := by sorry
