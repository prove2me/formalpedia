-- Prove2me | Theorems.hex_ce.hex_53.Thm_DirichletTransform_carlsonRIntegral_eq_carlsonRLaplaceIntegral
-- name    : DirichletTransform.carlsonRIntegral_eq_carlsonRLaplaceIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:27:12.391777+00:00
-- url     : https://prove2.me/theorems/ce532d9b-fe49-5214-bd6b-26dbe52b7b3e
-- title:
--   Dirichlet Transform: carlson RIntegral eq carlson RLaplace Integral
-- statement:
--   Carlson's inverse confluence formula in the native unregularized normalization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L455-L461
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L455-L461

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.PathConnected
public import Definitions.hex_83.hex_9b.Def_Carlson_R_Laplace
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRIntegral_eq_carlsonRLaplaceIntegral
    {a : ℂ} (ha : 0 < a.re) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    carlsonRIntegral (-a) b z = carlsonRLaplaceIntegral a b z := by sorry
