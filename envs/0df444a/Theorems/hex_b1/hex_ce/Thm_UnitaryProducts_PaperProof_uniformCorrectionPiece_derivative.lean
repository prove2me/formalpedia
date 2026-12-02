-- Prove2me | Theorems.hex_b1.hex_ce.Thm_UnitaryProducts_PaperProof_uniformCorrectionPiece_derivative
-- name    : UnitaryProducts.PaperProof.uniformCorrectionPiece_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:28.320046+00:00
-- url     : https://prove2.me/theorems/b1ce09a6-80fb-5048-b516-68210f8759ec
-- title:
--   Paper Proof: uniform Correction Piece derivative
-- statement:
--   The ODE differentiated along a fixed correction piece, including its endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L197-L214
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L197-L214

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

theorem UnitaryProducts.PaperProof.uniformCorrectionPiece_derivative (T : ℝ) {N : ℕ}
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    {j : ℤ} (hj : 0 ≤ j ∧ j ≤ (N : ℤ)) (s : ℝ) :
    HasDerivAt (uniformCorrectionPiece T N H Hd hH j)
      (((N : ℝ) * s - j) • ((T / N) • Hd ((j : ℝ) / N)) -
        I • (T • (H ((j : ℝ) / N) * uniformCorrectionPiece T N H Hd hH j s -
          uniformCorrectionPiece T N H Hd hH j s * H ((j : ℝ) / N)))) s := by sorry
