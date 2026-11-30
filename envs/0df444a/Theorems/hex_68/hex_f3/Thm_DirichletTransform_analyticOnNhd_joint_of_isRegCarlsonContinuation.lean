-- Prove2me | Theorems.hex_68.hex_f3.Thm_DirichletTransform_analyticOnNhd_joint_of_isRegCarlsonContinuation
-- name    : DirichletTransform.analyticOnNhd_joint_of_isRegCarlsonContinuation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:12.711996+00:00
-- url     : https://prove2.me/theorems/68f33481-dd16-5576-b8d4-702ec7f4cd36
-- title:
--   Dirichlet Transform: analytic On Nhd joint of is Reg Carlson Continuation
-- statement:
--   Any family already characterized by the native integral and entire parameter
--   dependence inherits joint holomorphy. No change of its definition is necessary.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/JointContinuation.lean#L64-L75
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/JointContinuation.lean#L64-L75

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

theorem DirichletTransform.analyticOnNhd_joint_of_isRegCarlsonContinuation
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {G : ((ι → ℂ) × (ι → ℂ)) → ℂ}
    (hG : ∀ z, Set.range z ⊆ Ω → IsRegCarlsonContinuation f z (fun b => G (b, z))) :
    AnalyticOnNhd ℂ G {p | Set.range p.2 ⊆ Ω} := by sorry
