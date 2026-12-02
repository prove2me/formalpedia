-- Prove2me | Theorems.hex_90.hex_01.Thm_UnitaryProducts_PaperProof_rounded_clock_primitive_regular
-- name    : UnitaryProducts.PaperProof.rounded_clock_primitive_regular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:01.984746+00:00
-- url     : https://prove2.me/theorems/9001d4b3-f96e-53ff-8755-109cecb467b4
-- title:
--   Paper Proof: rounded clock primitive regular
-- statement:
--   The integral of the rounded clock is continuous and has derivative `q`
--   away from a countable set. This is the scalar phase used in centering.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L378-L395
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L378-L395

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

theorem UnitaryProducts.PaperProof.rounded_clock_primitive_regular (T : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (UnitStepsProse.clock u : ℝ))
      (Icc 0 T) ∧
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo (0 : ℝ) T, t ∉ E →
      HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, (UnitStepsProse.clock u : ℝ))
        (UnitStepsProse.clock t : ℝ) t := by sorry
