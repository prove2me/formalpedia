-- Prove2me | Theorems.hex_69.hex_8e.Thm_DirichletTransform_tendsto_carlsonAffineForm_confluentVariables_pow
-- name    : DirichletTransform.tendsto_carlsonAffineForm_confluentVariables_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:02:01.268862+00:00
-- url     : https://prove2.me/theorems/698ed322-c69f-5f2f-aeda-56cc9e1882ff
-- title:
--   Dirichlet Transform: tendsto carlson Affine Form confluent Variables pow
-- statement:
--   Pointwise confluence of the natural-power Carlson kernel to the exponential kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L53-L59
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L53-L59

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

theorem DirichletTransform.tendsto_carlsonAffineForm_confluentVariables_pow (z : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    Tendsto (fun n : ℕ ↦ carlsonAffineForm (carlsonConfluentVariables n z) u ^ n)
      atTop (𝓝 (exp (carlsonAffineForm z u))) := by sorry
