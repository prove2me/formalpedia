-- Prove2me | Theorems.hex_ad.hex_7d.Thm_DirichletTransform_carlsonRLaplaceIntegral_eq_Gamma_mul_reg
-- name    : DirichletTransform.carlsonRLaplaceIntegral_eq_Gamma_mul_reg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:03:04.650305+00:00
-- url     : https://prove2.me/theorems/ad7d9ff4-74f4-569a-a5bb-72a2962fa489
-- title:
--   Dirichlet Transform: carlson RLaplace Integral eq Gamma mul reg
-- statement:
--   Regularization in the Dirichlet parameters commutes with Carlson's one-dimensional
--   Laplace--Mellin construction.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L49-L68
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L49-L68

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

theorem DirichletTransform.carlsonRLaplaceIntegral_eq_Gamma_mul_reg (a : ℂ) (b z : ι → ℂ) :
    carlsonRLaplaceIntegral a b z =
      Gamma (∑ i, b i) * regCarlsonRLaplaceIntegral a b z := by sorry
