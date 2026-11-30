-- Prove2me | Theorems.hex_93.hex_72.Thm_DirichletTransform_hasSum_regCarlsonR_div_factorial_eq_regCarlsonSIntegral
-- name    : DirichletTransform.hasSum_regCarlsonR_div_factorial_eq_regCarlsonSIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:03.529091+00:00
-- url     : https://prove2.me/theorems/93728a8e-4088-4593-a560-648ed1b96037
-- title:
--   Dirichlet Transform: has Sum reg Carlson R div factorial eq reg Carlson SIntegral
-- statement:
--   On the native convergence region, Carlson's exponential series is summable and its sum
--   is the regularized `S` integral.  This is the integral form of the power-series construction
--   in Sections 5.7--5.8.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L115-L181
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L115-L181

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

theorem DirichletTransform.hasSum_regCarlsonR_div_factorial_eq_regCarlsonSIntegral
    (z : ι → ℂ) {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b)
      (regCarlsonSIntegral b z) := by sorry
