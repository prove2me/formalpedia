-- Prove2me | Theorems.hex_94.hex_03.Thm_DirichletTransform_IsRegCarlsonSContinuation_eq_integral
-- name    : DirichletTransform.IsRegCarlsonSContinuation.eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:10.048825+00:00
-- url     : https://prove2.me/theorems/94035cff-56e8-579a-8cc4-8df06dbc37a4
-- title:
--   Is Reg Carlson SContinuation: eq integral
-- statement:
--   A regularized Carlson `S` continuation agrees with the native integral on its ordinary
--   domain of absolute convergence.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L32-L35
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L32-L35

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonSContinuation.eq_integral {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonSContinuation z G) {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    G b = regCarlsonSIntegral b z := by sorry
