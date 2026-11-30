-- Prove2me | Theorems.hex_af.hex_8f.Thm_DirichletTransform_regCarlsonDirichletAverage_perm
-- name    : DirichletTransform.regCarlsonDirichletAverage_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:23.783959+00:00
-- url     : https://prove2.me/theorems/af8fd2c5-ad88-44a8-8e45-421ba000e345
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average perm
-- statement:
--   Simultaneous permutation of the Dirichlet parameters and the variables leaves the native
--   regularized Carlson average unchanged.  This is the regularized form of Carlson's
--   Theorem 5.2-3.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L86-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L86-L95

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

theorem DirichletTransform.regCarlsonDirichletAverage_perm (b z : ι → ℂ) (f : ℂ → ℂ)
    (σ : Equiv.Perm ι) :
    regCarlsonDirichletAverage (b ∘ σ) (z ∘ σ) f =
      regCarlsonDirichletAverage b z f := by sorry
