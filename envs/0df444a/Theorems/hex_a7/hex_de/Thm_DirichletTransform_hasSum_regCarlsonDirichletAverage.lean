-- Prove2me | Theorems.hex_a7.hex_de.Thm_DirichletTransform_hasSum_regCarlsonDirichletAverage
-- name    : DirichletTransform.hasSum_regCarlsonDirichletAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:50:12.891666+00:00
-- url     : https://prove2.me/theorems/a7de4773-c710-5926-b8f9-eb5a51d1996f
-- title:
--   Dirichlet Transform: has Sum reg Carlson Dirichlet Average
-- statement:
--   A uniformly summably dominated series may be averaged term by term with respect to the
--   regularized Dirichlet density.  This is the general analytic core of Carlson's
--   Representation 5.7-2.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/PowerSeries.lean#L38-L87
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/PowerSeries.lean#L38-L87

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_e3.hex_1f.Def_Dirichlet_Average_PowerSeries
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasSum_regCarlsonDirichletAverage
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (z : ι → ℂ)
    (g : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (M : ℕ → ℝ)
    (hg : ∀ n, ContinuousOn (fun u : ι → ℝ ↦ g n (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι))
    (hM : Summable M)
    (hbound : ∀ n u, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι → ‖g n (carlsonAffineForm z u)‖ ≤ M n)
    (hsum : ∀ u, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι →
      HasSum (fun n ↦ g n (carlsonAffineForm z u)) (f (carlsonAffineForm z u))) :
    HasSum (fun n ↦ regCarlsonDirichletAverage b z (g n))
      (regCarlsonDirichletAverage b z f) := by sorry
