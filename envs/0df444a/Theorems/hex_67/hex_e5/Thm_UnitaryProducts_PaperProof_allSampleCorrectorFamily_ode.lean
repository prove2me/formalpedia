-- Prove2me | Theorems.hex_67.hex_e5.Thm_UnitaryProducts_PaperProof_allSampleCorrectorFamily_ode
-- name    : UnitaryProducts.PaperProof.allSampleCorrectorFamily_ode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:03.837376+00:00
-- url     : https://prove2.me/theorems/67e500f6-9ae8-52f7-b8c9-b670bd93c3d0
-- title:
--   Paper Proof: all Sample Corrector Family ode
-- statement:
--   Supporting identity for uniform sample cells.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L94-L102
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L94-L102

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

theorem UnitaryProducts.PaperProof.allSampleCorrectorFamily_ode (T : ℝ) (N : ℕ) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) {r : ℤ}
    (hr : 0 ≤ r ∧ r ≤ (N : ℤ)) (t : ℝ) :
    HasDerivAt (allSampleCorrectorFamily T N H Hd hH r)
      (t • ((T / (N : ℝ) ^ 2) • Hd ((r : ℝ) / N)) -
        I • (((T / N) • H ((r : ℝ) / N)) * allSampleCorrectorFamily T N H Hd hH r t -
          allSampleCorrectorFamily T N H Hd hH r t * ((T / N) • H ((r : ℝ) / N)))) t := by sorry
