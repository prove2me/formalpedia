-- Prove2me | Theorems.hex_4d.hex_69.Thm_UnitaryProducts_PaperProof_uniform_residual_step
-- name    : UnitaryProducts.PaperProof.uniform_residual_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:03:22.033912+00:00
-- url     : https://prove2.me/theorems/4d69aa56-3d76-5b4e-8f0d-255608831ea1
-- title:
--   Paper Proof: uniform residual step
-- statement:
--   Every mesh interval has the same sharp residual integral, including the first and last.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L491-L509
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L491-L509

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

theorem UnitaryProducts.PaperProof.uniform_residual_step [NeZero d] {T : ℝ} (hT : 0 ≤ T) {N j : ℕ}
    (hj : j < N) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ}
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w) :
    let R := uniformPieceResidual T N H (uniformCorrectionPiece T N H Hd hH)
    let c₀ := frameBound w-frameBound (w/2)/2
    IntervalIntegrable R volume ((j : ℝ)/N) (((j : ℝ)+1)/N) ∧
    (∫ s in (j : ℝ)/N..((j : ℝ)+1)/N, ‖R s‖) ≤
      T/(N:ℝ)^3 * (M/24+(c₀/4+1/64)*(T/N)*L^2) := by sorry
