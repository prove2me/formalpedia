-- Prove2me | Theorems.hex_79.hex_4c.Thm_ProbabilityTheory_regDirichletIntegral_normalization
-- name    : ProbabilityTheory.regDirichletIntegral_normalization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:40.749982+00:00
-- url     : https://prove2.me/theorems/794c2db5-12a5-451e-a57a-6117944676ce
-- title:
--   Probability Theory: reg Dirichlet Integral normalization
-- statement:
--   The regularized Dirichlet density integrated over the standard simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L76-L103
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L76-L103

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

theorem ProbabilityTheory.regDirichletIntegral_normalization (b : ι → ℂ) (hb : b ∈ mvBetaConvergent) :
    ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, regDirichletDensity b u ∂stdSimplexMeasure =
    1 / Gamma (∑ i, b i) := by sorry
