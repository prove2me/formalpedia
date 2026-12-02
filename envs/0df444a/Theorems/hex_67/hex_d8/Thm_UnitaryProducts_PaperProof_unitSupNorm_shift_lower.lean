-- Prove2me | Theorems.hex_67.hex_d8.Thm_UnitaryProducts_PaperProof_unitSupNorm_shift_lower
-- name    : UnitaryProducts.PaperProof.unitSupNorm_shift_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:33.926051+00:00
-- url     : https://prove2.me/theorems/67d8151d-624a-586a-8661-abb660af6ba7
-- title:
--   Paper Proof: unit Sup Norm shift lower
-- statement:
--   The coercive lower bound for the scalar-centering objective in Theorem 4.2.
--   Together with its Lipschitz continuity, this confines a minimizer to a compact interval.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L175-L184
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L175-L184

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

theorem UnitaryProducts.PaperProof.unitSupNorm_shift_lower [NeZero d] {D : ℝ → 𝕄}
    (hD : ContinuousOn D (Icc (0 : ℝ) 1)) (b : ℝ) :
    |b| - unitSupNorm D ≤ unitSupNorm (fun s ↦ D s - b • (1 : 𝕄)) := by sorry
