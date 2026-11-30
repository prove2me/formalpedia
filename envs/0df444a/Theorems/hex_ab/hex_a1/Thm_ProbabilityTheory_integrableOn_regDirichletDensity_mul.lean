-- Prove2me | Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul
-- name    : ProbabilityTheory.integrableOn_regDirichletDensity_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:08:02.999818+00:00
-- url     : https://prove2.me/theorems/aba13fe1-079d-52dd-a22f-536d26b1d795
-- title:
--   Probability Theory: integrable On reg Dirichlet Density mul
-- statement:
--   Continuous functions are integrable over the standard simplex with respect to the
--   regularized Dirichlet density.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L107-L156
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L107-L156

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

theorem ProbabilityTheory.integrableOn_regDirichletDensity_mul
    (b : ι → ℂ) (hb : b ∈ mvBetaConvergent)
    {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    IntegrableOn
      (fun u => regDirichletDensity b u * f u)
      (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure := by sorry
