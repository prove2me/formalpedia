-- Prove2me | Theorems.hex_bb.hex_61.Thm_UnitaryProducts_PaperProof_unitCenteredNorm_attained
-- name    : UnitaryProducts.PaperProof.unitCenteredNorm_attained
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:34.188053+00:00
-- url     : https://prove2.me/theorems/bb6151cd-726f-5183-82d7-913f6282945e
-- title:
--   Paper Proof: unit Centered Norm attained
-- statement:
--   A continuous matrix path attains the scalar minimum defining `L`, and
--   its centered norm is at most the uncentered maximum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L188-L221
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L188-L221

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.unitCenteredNorm_attained {D : ℝ → 𝕄}
    (hD : ContinuousOn D (Icc (0 : ℝ) 1)) :
    (∃ b : ℝ, unitSupNorm (fun s ↦ D s - b • (1 : 𝕄)) = unitCenteredNorm D) ∧
      0 ≤ unitCenteredNorm D ∧ unitCenteredNorm D ≤ unitSupNorm D := by sorry
