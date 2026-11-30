-- Prove2me | Theorems.hex_bd.hex_f7.Thm_DirichletTransform_differentiable_regCarlsonTaylorPartialSum
-- name    : DirichletTransform.differentiable_regCarlsonTaylorPartialSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:03:31.043517+00:00
-- url     : https://prove2.me/theorems/bdf7b541-8f27-53ad-af6d-9580b92470b9
-- title:
--   Dirichlet Transform: differentiable reg Carlson Taylor Partial Sum
-- statement:
--   Every finite partial sum in Carlson's Taylor-series construction is entire in the
--   Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/PowerSeries.lean#L92-L102
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/PowerSeries.lean#L92-L102

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_e3.hex_1f.Def_Dirichlet_Average_PowerSeries
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.differentiable_regCarlsonTaylorPartialSum
    (A : ℂ) (a : ℕ → ℂ) (z : ι → ℂ) (N : ℕ) :
    Differentiable ℂ
      (fun b ↦ ∑ n ∈ Finset.range N, a n * regCarlsonR n (fun i ↦ z i - A) b) := by sorry
