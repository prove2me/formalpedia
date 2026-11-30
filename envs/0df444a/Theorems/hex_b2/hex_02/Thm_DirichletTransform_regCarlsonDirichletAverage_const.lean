-- Prove2me | Theorems.hex_b2.hex_02.Thm_DirichletTransform_regCarlsonDirichletAverage_const
-- name    : DirichletTransform.regCarlsonDirichletAverage_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:50.294945+00:00
-- url     : https://prove2.me/theorems/b202a944-35a0-45cf-8d36-081880e3260e
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average const
-- statement:
--   On the diagonal, the native regularized Carlson average is `f(w) / Γ(∑ i, b i)`.
--   This is the regularized form of Carlson's equation (5.2-2).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L99-L113
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L99-L113

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonDirichletAverage_const (f : ℂ → ℂ) (w : ℂ)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonDirichletAverage b (fun _ ↦ w) f =
      f w / Gamma (∑ i, b i) := by sorry
