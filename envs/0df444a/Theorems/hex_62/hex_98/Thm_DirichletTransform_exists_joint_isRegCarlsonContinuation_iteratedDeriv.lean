-- Prove2me | Theorems.hex_62.hex_98.Thm_DirichletTransform_exists_joint_isRegCarlsonContinuation_iteratedDeriv
-- name    : DirichletTransform.exists_joint_isRegCarlsonContinuation_iteratedDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:05.851633+00:00
-- url     : https://prove2.me/theorems/6298b128-a27e-52e6-aadc-cb9fa7d2e192
-- title:
--   Dirichlet Transform: exists joint is Reg Carlson Continuation iterated Deriv
-- statement:
--   **Carlson 6.3-6, continuation assertion for every derivative order.** This is the
--   joint holomorphic extension of `F⁽ⁿ⁾(b,z) / Γ(∑ bᵢ)` to all complex Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/JointContinuation.lean#L79-L88
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/JointContinuation.lean#L79-L88

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_joint_isRegCarlsonContinuation_iteratedDeriv
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) (n : ℕ) :
    ∃ G : ((ι → ℂ) × (ι → ℂ)) → ℂ,
      AnalyticOnNhd ℂ G {p | Set.range p.2 ⊆ Ω} ∧
      ∀ z, Set.range z ⊆ Ω → IsRegCarlsonContinuation (iteratedDeriv n f) z (fun b => G (b, z)) := by sorry
