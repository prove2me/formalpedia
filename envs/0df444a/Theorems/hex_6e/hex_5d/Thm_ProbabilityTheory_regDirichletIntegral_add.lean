-- Prove2me | Theorems.hex_6e.hex_5d.Thm_ProbabilityTheory_regDirichletIntegral_add
-- name    : ProbabilityTheory.regDirichletIntegral_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:22:32.712106+00:00
-- url     : https://prove2.me/theorems/6e5d8b52-7342-5496-b2ca-e295cad48233
-- title:
--   Probability Theory: reg Dirichlet Integral add
-- statement:
--   `regDirichletIntegral` is additive.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L196-L208
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L196-L208

module
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.regDirichletIntegral_add (b : ι → ℂ) {f g : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι))
    (hg : ContinuousOn g (Convexity.StdSimplex.coordinateSet ℝ ι))
    (hb : b ∈ mvBetaConvergent) :
    regDirichletIntegral b (fun u => f u + g u) =
    regDirichletIntegral b f + regDirichletIntegral b g := by sorry
