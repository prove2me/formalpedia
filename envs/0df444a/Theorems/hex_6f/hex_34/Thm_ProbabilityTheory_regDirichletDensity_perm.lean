-- Prove2me | Theorems.hex_6f.hex_34.Thm_ProbabilityTheory_regDirichletDensity_perm
-- name    : ProbabilityTheory.regDirichletDensity_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:22:28.529965+00:00
-- url     : https://prove2.me/theorems/6f34da8f-c06c-59d4-a11b-3092f427ca4e
-- title:
--   Probability Theory: reg Dirichlet Density perm
-- statement:
--   Simultaneously permuting the parameters and coordinates leaves the regularized Dirichlet
--   density unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L57-L66
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L57-L66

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

theorem ProbabilityTheory.regDirichletDensity_perm (b : ι → ℂ) (σ : Equiv.Perm ι) (u : ι → ℝ) :
    regDirichletDensity (b ∘ σ) (u ∘ σ) = regDirichletDensity b u := by sorry
