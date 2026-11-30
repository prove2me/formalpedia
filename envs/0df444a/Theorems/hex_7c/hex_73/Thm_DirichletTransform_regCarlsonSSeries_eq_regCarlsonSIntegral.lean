-- Prove2me | Theorems.hex_7c.hex_73.Thm_DirichletTransform_regCarlsonSSeries_eq_regCarlsonSIntegral
-- name    : DirichletTransform.regCarlsonSSeries_eq_regCarlsonSIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:43.705671+00:00
-- url     : https://prove2.me/theorems/7c73f724-3e0d-4162-8c35-b25130485179
-- title:
--   Dirichlet Transform: reg Carlson SSeries eq reg Carlson SIntegral
-- statement:
--   On the native convergence region, the series construction of the regularized `S`
--   function agrees with its defining Dirichlet integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L192-L196
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L192-L196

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

theorem DirichletTransform.regCarlsonSSeries_eq_regCarlsonSIntegral
    (z : ι → ℂ) {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonSSeries z b = regCarlsonSIntegral b z := by sorry
