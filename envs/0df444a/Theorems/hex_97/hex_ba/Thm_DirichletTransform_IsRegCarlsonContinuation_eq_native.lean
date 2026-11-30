-- Prove2me | Theorems.hex_97.hex_ba.Thm_DirichletTransform_IsRegCarlsonContinuation_eq_native
-- name    : DirichletTransform.IsRegCarlsonContinuation.eq_native
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:35.207459+00:00
-- url     : https://prove2.me/theorems/97ba5e93-3ad7-40d0-9c22-109b2c7933e4
-- title:
--   Is Reg Carlson Continuation: eq native
-- statement:
--   A regularized Carlson continuation agrees with the native integral wherever that integral
--   is absolutely convergent.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L63-L67
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L63-L67

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonContinuation.eq_native {f : ℂ → ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonContinuation f z G)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    G b = regCarlsonDirichletAverage b z f := by sorry
