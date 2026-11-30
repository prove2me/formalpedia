-- Prove2me | Theorems.hex_c3.hex_24.Thm_DirichletTransform_IsRegCarlsonContinuation_associated
-- name    : DirichletTransform.IsRegCarlsonContinuation.associated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:35.761542+00:00
-- url     : https://prove2.me/theorems/c3243e75-3284-597c-aa35-4a949f1028ff
-- title:
--   Is Reg Carlson Continuation: associated
-- statement:
--   Carlson's relation 5.6-4, in regularized form on the entire parameter space.
--   `D` averages `f'`, while `H` averages `w * f'(w)`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L160-L189
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L160-L189

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
set_option autoImplicit true
@[expose] public section
open Complex Set MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonContinuation.associated
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {z : ι → ℂ} (hz : range z ⊆ Ω) {G D H : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonContinuation f z G) (hD : IsRegCarlsonContinuation (deriv f) z D)
    (hH : IsRegCarlsonContinuation (fun w => w * deriv f w) z H)
    (b : ι → ℂ) (i : ι) :
    G b = H (addDirichletUnit b i) - z i * D (addDirichletUnit b i) +
      (∑ j, b j) * G (addDirichletUnit b i) := by sorry
