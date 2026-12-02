-- Prove2me | Theorems.hex_8b.hex_ad.Thm_UnitaryProducts_PaperProof_uniform_residual_step_of_profile
-- name    : UnitaryProducts.PaperProof.uniform_residual_step_of_profile
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:22.00984+00:00
-- url     : https://prove2.me/theorems/8badebf5-0ccc-5aa7-95b6-e786a8930123
-- title:
--   Paper Proof: uniform residual step of profile
-- statement:
--   Integrate a supplied residual profile over one mesh interval.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L447-L488
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L447-L488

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

theorem UnitaryProducts.PaperProof.uniform_residual_step_of_profile {T : ℝ} {N j : ℕ} (hj : j < N)
    (R : ℝ → 𝕄) (hmR : AEStronglyMeasurable R (volume.restrict (Icc (0 : ℝ) 1)))
    (L M c₀ : ℝ)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1,
      (N : ℝ) * s + 1 / 2 ≠ (clock (N * s) : ℝ) →
      ‖R s‖ ≤ T / (N : ℝ) ^ 2 *
        (M * ((N : ℝ) * s - clock (N * s)) ^ 2 / 2 +
          |(N : ℝ) * s - clock (N * s)| *
            (c₀ + ((N : ℝ) * s - clock (N * s)) ^ 2 / 2) * (T / N) * L ^ 2)) :
    IntervalIntegrable R volume ((j : ℝ)/N) (((j : ℝ)+1)/N) ∧
    (∫ s in (j : ℝ)/N..((j : ℝ)+1)/N, ‖R s‖) ≤
      T/(N:ℝ)^3 * (M/24+(c₀/4+1/64)*(T/N)*L^2) := by sorry
