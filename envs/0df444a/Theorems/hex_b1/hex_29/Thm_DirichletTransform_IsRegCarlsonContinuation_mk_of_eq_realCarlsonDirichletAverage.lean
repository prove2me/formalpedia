-- Prove2me | Theorems.hex_b1.hex_29.Thm_DirichletTransform_IsRegCarlsonContinuation_mk_of_eq_realCarlsonDirichletAverage
-- name    : DirichletTransform.IsRegCarlsonContinuation.mk_of_eq_realCarlsonDirichletAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:20.098278+00:00
-- url     : https://prove2.me/theorems/b12981b9-9abc-56ec-b5d1-906fee2c77da
-- title:
--   Is Reg Carlson Continuation: mk of eq real Carlson Dirichlet Average
-- statement:
--   An entire candidate which has the probability-average values on positive real parameters
--   is a Carlson continuation, provided one continuation is already known to exist.  The reference
--   continuation is used only for uniqueness.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L119-L130
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L119-L130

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

theorem DirichletTransform.IsRegCarlsonContinuation.mk_of_eq_realCarlsonDirichletAverage [Nonempty ι]
    {f : ℂ → ℂ} {z : ι → ℂ} {G H : (ι → ℂ) → ℂ}
    (hG : AnalyticOnNhd ℂ G Set.univ) (hH : IsRegCarlsonContinuation f z H)
    (hEq : ∀ b : ι → ℝ, b ∈ mvRealBetaDomain →
      G (fun i ↦ (b i : ℂ)) =
        realCarlsonDirichletAverage b z f / Gamma (∑ i, (b i : ℂ))) :
    IsRegCarlsonContinuation f z G := by sorry
