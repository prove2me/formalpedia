-- Prove2me | Theorems.hex_a5.hex_1d.Thm_UnitaryProducts_PaperProof_rounded_clock_monotone
-- name    : UnitaryProducts.PaperProof.rounded_clock_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:55.926497+00:00
-- url     : https://prove2.me/theorems/a51dc80f-dfc8-5f6a-8cdb-2311b65a8de2
-- title:
--   Paper Proof: rounded clock monotone
-- statement:
--   The rounded clock is monotone, so its discontinuity set is countable.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L371-L374
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L371-L374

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

theorem UnitaryProducts.PaperProof.rounded_clock_monotone : Monotone (fun t : ℝ ↦ (UnitStepsProse.clock t : ℝ)) := by sorry
