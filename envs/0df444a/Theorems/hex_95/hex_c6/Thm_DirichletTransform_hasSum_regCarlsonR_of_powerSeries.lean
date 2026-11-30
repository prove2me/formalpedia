-- Prove2me | Theorems.hex_95.hex_c6.Thm_DirichletTransform_hasSum_regCarlsonR_of_powerSeries
-- name    : DirichletTransform.hasSum_regCarlsonR_of_powerSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:26.495051+00:00
-- url     : https://prove2.me/theorems/95c6d4a3-1a4f-489a-8c44-cd21754f086c
-- title:
--   Dirichlet Transform: has Sum reg Carlson R of power Series
-- statement:
--   Carlson's Representation 5.7-2 in regularized form.  The hypotheses state uniform
--   summable domination and pointwise summation of the scalar power series on the convex hull of
--   the supplied variables.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/PowerSeries.lean#L36-L75
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/PowerSeries.lean#L36-L75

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

theorem DirichletTransform.hasSum_regCarlsonR_of_powerSeries
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (A : ℂ) (a : ℕ → ℂ)
    (z : ι → ℂ) (f : ℂ → ℂ) (M : ℕ → ℝ) (hM : Summable M)
    (hbound : ∀ n u, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι →
      ‖a n * (carlsonAffineForm z u - A) ^ n‖ ≤ M n)
    (hsum : ∀ u, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι →
      HasSum (fun n ↦ a n * (carlsonAffineForm z u - A) ^ n)
        (f (carlsonAffineForm z u))) :
    HasSum (fun n ↦ a n * regCarlsonR n (shiftCarlsonVariables A z) b)
      (regCarlsonDirichletAverage b z f) := by sorry
