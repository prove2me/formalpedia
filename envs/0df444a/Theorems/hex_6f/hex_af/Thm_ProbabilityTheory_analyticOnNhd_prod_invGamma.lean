-- Prove2me | Theorems.hex_6f.hex_af.Thm_ProbabilityTheory_analyticOnNhd_prod_invGamma
-- name    : ProbabilityTheory.analyticOnNhd_prod_invGamma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:28.258274+00:00
-- url     : https://prove2.me/theorems/6faf2978-bb23-53fe-a5b1-aa3267944458
-- title:
--   Probability Theory: analytic On Nhd prod inv Gamma
-- statement:
--   The product of reciprocal Gamma factors used to regularize a Dirichlet integral is entire
--   in the parameter vector.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Analytic.lean#L33-L48
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Analytic.lean#L33-L48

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

theorem ProbabilityTheory.analyticOnNhd_prod_invGamma :
    AnalyticOnNhd ℂ (fun b : ι → ℂ ↦ ∏ i, (Gamma (b i))⁻¹) Set.univ := by sorry
