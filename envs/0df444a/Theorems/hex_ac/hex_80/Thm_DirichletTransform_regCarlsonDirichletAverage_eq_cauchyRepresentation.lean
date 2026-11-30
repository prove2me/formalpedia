-- Prove2me | Theorems.hex_ac.hex_80.Thm_DirichletTransform_regCarlsonDirichletAverage_eq_cauchyRepresentation
-- name    : DirichletTransform.regCarlsonDirichletAverage_eq_cauchyRepresentation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:49:49.485231+00:00
-- url     : https://prove2.me/theorems/ac803101-dc56-59fb-a18f-c7e1866eb5f1
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average eq cauchy Representation
-- statement:
--   Carlson's averaged Cauchy representation on a circle, for the zeroth derivative.
--   The native integral requires positive real parts of the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L271-L278
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Cauchy.lean#L271-L278

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonDirichletAverage_eq_cauchyRepresentation
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (z : ι → ℂ)
    {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball c R))
    (hz : Set.range z ⊆ ball c R) :
    regCarlsonDirichletAverage b z f = regCarlsonCauchyRepresentation b z c R f := by sorry
