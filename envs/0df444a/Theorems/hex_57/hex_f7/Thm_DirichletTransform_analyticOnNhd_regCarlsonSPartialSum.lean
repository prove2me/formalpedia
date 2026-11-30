-- Prove2me | Theorems.hex_57.hex_f7.Thm_DirichletTransform_analyticOnNhd_regCarlsonSPartialSum
-- name    : DirichletTransform.analyticOnNhd_regCarlsonSPartialSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:38.411716+00:00
-- url     : https://prove2.me/theorems/57f7a2ec-cd96-59cd-93a8-a26f421c7f73
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson SPartial Sum
-- statement:
--   Every partial sum in Carlson's construction is entire in the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L78-L85
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L78-L85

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

theorem DirichletTransform.analyticOnNhd_regCarlsonSPartialSum (N : ℕ) (z : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonSPartialSum N z) Set.univ := by sorry
