-- Prove2me | Theorems.hex_a3.hex_b1.Thm_DirichletTransform_analyticOnNhd_regCarlsonSSeries
-- name    : DirichletTransform.analyticOnNhd_regCarlsonSSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:03.269055+00:00
-- url     : https://prove2.me/theorems/a3b10ace-b94d-4d5e-abb7-0b12295870ec
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson SSeries
-- statement:
--   Carlson's series construction is entire in all Dirichlet parameters.  This is the
--   analytic assertion in Corollary 6.3-3; its proof is the locally uniform version of the
--   coefficient estimate used above for pointwise summability.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L201-L211
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L201-L211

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

theorem DirichletTransform.analyticOnNhd_regCarlsonSSeries (z : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonSSeries z) Set.univ := by sorry
