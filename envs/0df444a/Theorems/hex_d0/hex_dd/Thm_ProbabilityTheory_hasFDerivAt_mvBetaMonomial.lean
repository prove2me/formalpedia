-- Prove2me | Theorems.hex_d0.hex_dd.Thm_ProbabilityTheory_hasFDerivAt_mvBetaMonomial
-- name    : ProbabilityTheory.hasFDerivAt_mvBetaMonomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:34:43.874978+00:00
-- url     : https://prove2.me/theorems/d0ddaa5e-2f21-5d91-9b1e-092424f57e52
-- title:
--   Probability Theory: has FDeriv At mv Beta Monomial
-- statement:
--   The Dirichlet monomial `∏ i, (u i) ^ (b i - 1)` is entire in the parameter vector at
--   every interior simplex point.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Analytic.lean#L52-L82
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Analytic.lean#L52-L82

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.hasFDerivAt_mvBetaMonomial {u : ι → ℝ} (hu : ∀ i, 0 < u i) (b : ι → ℂ) :
    HasFDerivAt (fun c : ι → ℂ ↦ ∏ i, (u i : ℂ) ^ (c i - 1))
      (∑ i, ((Complex.log (u i : ℂ) * ∏ j, (u j : ℂ) ^ (b j - 1)) •
        (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ))) b := by sorry
