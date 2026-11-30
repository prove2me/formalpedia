-- Prove2me | Theorems.hex_c0.hex_0a.Thm_DirichletTransform_IsRegCarlsonContinuation_mul_arg
-- name    : DirichletTransform.IsRegCarlsonContinuation.mul_arg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:31:01.413881+00:00
-- url     : https://prove2.me/theorems/c00a1f41-c0a9-4bcc-90d2-8c902d17e165
-- title:
--   Is Reg Carlson Continuation: mul arg
-- statement:
--   Entire-parameter multiplication-by-argument identity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L141-L156
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L141-L156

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

theorem DirichletTransform.IsRegCarlsonContinuation.mul_arg {f : ℂ → ℂ} {z : ι → ℂ}
    {G H : (ι → ℂ) → ℂ} (hG : IsRegCarlsonContinuation f z G)
    (hH : IsRegCarlsonContinuation (fun w => w * f w) z H)
    (hf : ContinuousOn (fun u => f (carlsonAffineForm z u)) (Convexity.StdSimplex.coordinateSet ℝ ι))
    (b : ι → ℂ) : H b = ∑ i, z i * (b i * G (addDirichletUnit b i)) := by sorry
