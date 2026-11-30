-- Prove2me | Theorems.hex_8c.hex_f8.Thm_Complex_integrableOn_mvBetaMonomial
-- name    : Complex.integrableOn_mvBetaMonomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:36:02.22407+00:00
-- url     : https://prove2.me/theorems/8cf8987d-c239-423e-9ef4-e6e2de2468c0
-- title:
--   Complex: integrable On mv Beta Monomial
-- statement:
--   The complex Dirichlet monomial is integrable on the simplex whenever every parameter
--   has positive real part.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Complex.lean#L31-L82
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Complex.lean#L31-L82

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

theorem Complex.integrableOn_mvBetaMonomial
    (b : ι → ℂ) (hb : b ∈ mvBetaConvergent) :
    IntegrableOn (fun u : ι → ℝ ↦ ∏ i, (u i : ℂ) ^ (b i - 1))
      (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure := by sorry
