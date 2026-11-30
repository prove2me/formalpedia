-- Prove2me | Theorems.hex_86.hex_af.Thm_DirichletTransform_IsRegCarlsonContinuation_eq_circleIntegral
-- name    : DirichletTransform.IsRegCarlsonContinuation.eq_circleIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:54:51.631234+00:00
-- url     : https://prove2.me/theorems/86aff845-ae94-55c1-997f-695059dc31b5
-- title:
--   Is Reg Carlson Continuation: eq circle Integral
-- statement:
--   Any established entire continuation has the circle-Cauchy representation
--   at every complex Dirichlet parameter, including poles of the unregularized average.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L118-L126
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L118-L126

module
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonContinuation.eq_circleIntegral {n : ℕ}
    {f : ℂ → ℂ} {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonContinuation (iteratedDeriv n f) z G)
    {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (hz : Set.range z ⊆ ball c R) (b : ι → ℂ) :
    G b = (n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∮ s in C(c, R), continuedRegCarlsonResolvent n b z s * f s := by sorry
