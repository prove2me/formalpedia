-- Prove2me | Theorems.hex_d2.hex_ba.Thm_DirichletTransform_carlsonEulerPoissonOperator_regCarlsonDirichletAverage
-- name    : DirichletTransform.carlsonEulerPoissonOperator_regCarlsonDirichletAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:51.849064+00:00
-- url     : https://prove2.me/theorems/d2ba5e1f-1c01-4f93-9ba2-d51bfb94a990
-- title:
--   Dirichlet Transform: carlson Euler Poisson Operator reg Carlson Dirichlet Average
-- statement:
--   **Carlson 5.4-1, regularized form.** A regularized Carlson average of a function
--   holomorphic on a convex domain satisfies the Euler--Poisson system on node vectors contained
--   in that domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Deriv.lean#L138-L177
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Deriv.lean#L138-L177

module
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonEulerPoissonOperator_regCarlsonDirichletAverage
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (i j : ι) :
    carlsonEulerPoissonOperator i j b z
      (fun w => regCarlsonDirichletAverage b w f) = 0 := by sorry
