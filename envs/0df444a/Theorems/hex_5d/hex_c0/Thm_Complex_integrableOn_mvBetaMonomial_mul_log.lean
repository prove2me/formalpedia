-- Prove2me | Theorems.hex_5d.hex_c0.Thm_Complex_integrableOn_mvBetaMonomial_mul_log
-- name    : Complex.integrableOn_mvBetaMonomial_mul_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:20:44.357349+00:00
-- url     : https://prove2.me/theorems/5dc022e6-eb93-5d8b-bc81-058fb8f2e7d2
-- title:
--   Complex: integrable On mv Beta Monomial mul log
-- statement:
--   Multiplying one factor of a convergent Dirichlet monomial by the logarithm of its
--   coordinate preserves integrability.  This is the basic domination estimate needed when
--   differentiating a simplex Mellin integral with respect to a parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Complex.lean#L87-L165
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Complex.lean#L87-L165

module
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c4.hex_50.Def_Dirichlet_Beta_Complex
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]

theorem Complex.integrableOn_mvBetaMonomial_mul_log
    (b : ι → ℂ) (hb : b ∈ mvBetaConvergent) (i : ι) :
    IntegrableOn
      (fun u : ι → ℝ ↦
        (∏ j, (u j : ℂ) ^ (b j - 1)) * Complex.log (u i : ℂ))
      (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure := by sorry
