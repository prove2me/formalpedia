-- Prove2me | Theorems.hex_64.hex_0d.Thm_DirichletTransform_norm_carlsonAffineForm_confluentVariables_pow_le
-- name    : DirichletTransform.norm_carlsonAffineForm_confluentVariables_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:02:05.856054+00:00
-- url     : https://prove2.me/theorems/640d9850-f320-522a-83ca-537ce6e0977b
-- title:
--   Dirichlet Transform: norm carlson Affine Form confluent Variables pow le
-- statement:
--   A uniform bound for the natural-power kernels occurring in Carlson's confluence limit.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L62-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L62-L95

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.norm_carlsonAffineForm_confluentVariables_pow_le (n : ℕ) (z : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    ‖carlsonAffineForm (carlsonConfluentVariables n z) u ^ n‖ ≤
      Real.exp (∑ i, ‖z i‖) := by sorry
