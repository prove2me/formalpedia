-- Prove2me | Theorems.hex_b7.hex_81.Thm_ProbabilityTheory_regDirichletIntegral_eq_prod_invGamma_mul
-- name    : ProbabilityTheory.regDirichletIntegral_eq_prod_invGamma_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:33:01.577054+00:00
-- url     : https://prove2.me/theorems/b7812547-1157-4445-9a25-3e901297ed52
-- title:
--   Probability Theory: reg Dirichlet Integral eq prod inv Gamma mul
-- statement:
--   Regularization amounts to multiplying the native, totalized simplex Mellin integral by
--   the product of reciprocal Gamma factors. This identity does not require convergence.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L180-L193
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean#L180-L193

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

theorem ProbabilityTheory.regDirichletIntegral_eq_prod_invGamma_mul
    (b : ι → ℂ) (f : (ι → ℝ) → ℂ) :
    regDirichletIntegral b f =
      (∏ i, (Gamma (b i))⁻¹) *
        ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, (∏ i, (u i : ℂ) ^ (b i - 1)) * f u
          ∂stdSimplexMeasure := by sorry
