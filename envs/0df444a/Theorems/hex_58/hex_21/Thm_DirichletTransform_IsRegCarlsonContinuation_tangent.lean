-- Prove2me | Theorems.hex_58.hex_21.Thm_DirichletTransform_IsRegCarlsonContinuation_tangent
-- name    : DirichletTransform.IsRegCarlsonContinuation.tangent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:12:39.284053+00:00
-- url     : https://prove2.me/theorems/582111b4-d214-4b75-8319-a07c25b381d1
-- title:
--   Is Reg Carlson Continuation: tangent
-- statement:
--   The tangential associated relation, with no restrictions on the parameters.
--   The coincident-index case is included.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L53-L75
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L53-L75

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

theorem DirichletTransform.IsRegCarlsonContinuation.tangent
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {z : ι → ℂ} (hz : range z ⊆ Ω) {G D : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonContinuation f z G) (hD : IsRegCarlsonContinuation (deriv f) z D)
    (b : ι → ℂ) (i j : ι) :
    (z i - z j) * D (addDirichletUnit (addDirichletUnit b j) i) =
      G (addDirichletUnit b i) - G (addDirichletUnit b j) := by sorry
