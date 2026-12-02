-- Prove2me | Theorems.hex_65.hex_a9.Thm_UnitaryProducts_PaperProof_uniform_clock_integral_continuous
-- name    : UnitaryProducts.PaperProof.uniform_clock_integral_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:29.131237+00:00
-- url     : https://prove2.me/theorems/65a9e39d-c725-588f-a012-6b5b61b61d66
-- title:
--   Paper Proof: uniform clock integral continuous
-- statement:
--   Shift a full mesh step to the centered cell using clock-error periodicity.
--   The centered-cell change of variables includes both endpoint halves.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L393-L415
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L393-L415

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

theorem UnitaryProducts.PaperProof.uniform_clock_integral_continuous {N j : ℕ} {f : ℝ → ℝ}
    (hc : Continuous f) :
    (∫ s in (j : ℝ)/N..((j : ℝ)+1)/N, f |((N : ℝ) * s - clock (N * s))|) =
      (2/N)*(∫ t in (0 : ℝ)..(1/2), f t) := by sorry
