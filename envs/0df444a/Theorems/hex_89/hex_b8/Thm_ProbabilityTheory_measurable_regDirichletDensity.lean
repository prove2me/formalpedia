-- Prove2me | Theorems.hex_89.hex_b8.Thm_ProbabilityTheory_measurable_regDirichletDensity
-- name    : ProbabilityTheory.measurable_regDirichletDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:29.010956+00:00
-- url     : https://prove2.me/theorems/89b82fff-0708-49f3-aaf3-155aef3f5ca0
-- title:
--   Probability Theory: measurable reg Dirichlet Density
-- statement:
--   The regularized Dirichlet density is a measurable function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L69-L73
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L69-L73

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

theorem ProbabilityTheory.measurable_regDirichletDensity (b : ι → ℂ) :
    Measurable (regDirichletDensity b) := by sorry
