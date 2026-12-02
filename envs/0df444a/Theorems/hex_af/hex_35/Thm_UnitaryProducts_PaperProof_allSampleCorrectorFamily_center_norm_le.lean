-- Prove2me | Theorems.hex_af.hex_35.Thm_UnitaryProducts_PaperProof_allSampleCorrectorFamily_center_norm_le
-- name    : UnitaryProducts.PaperProof.allSampleCorrectorFamily_center_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:03.393518+00:00
-- url     : https://prove2.me/theorems/af358234-0892-56dc-954d-6a618b15ef2d
-- title:
--   Paper Proof: all Sample Corrector Family center norm le
-- statement:
--   Supporting identity for uniform sample cells.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L160-L173
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L160-L173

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

theorem UnitaryProducts.PaperProof.allSampleCorrectorFamily_center_norm_le {T : ℝ} (hT : 0 ≤ T)
    (N : ℕ) (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w)
    {r : ℤ} (hr : 0 ≤ r ∧ r ≤ (N : ℤ)) :
    ‖allSampleCorrectorFamily T N H Hd hH r 0‖ ≤
      (frameBound w - frameBound (w / 2) / 2) * T / (N : ℝ) ^ 2 *
        ‖Hd ((r : ℝ) / N)‖ := by sorry
