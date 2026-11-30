-- Prove2me | Theorems.hex_5f.hex_26.Thm_DirichletTransform_regCarlsonDirichletAverage_mul_arg
-- name    : DirichletTransform.regCarlsonDirichletAverage_mul_arg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:29:18.683074+00:00
-- url     : https://prove2.me/theorems/5f267c97-c8de-5670-9962-b23133f2672e
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average mul arg
-- statement:
--   Multiplication of the function being averaged by its argument is a weighted
--   sum of parameter shifts, on the native integral domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L117-L138
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L117-L138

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

theorem DirichletTransform.regCarlsonDirichletAverage_mul_arg {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (f : ℂ → ℂ)
    (hf : ContinuousOn (fun u => f (carlsonAffineForm z u)) (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    regCarlsonDirichletAverage b z (fun w => w * f w) =
      ∑ i, z i * (b i * regCarlsonDirichletAverage (addDirichletUnit b i) z f) := by sorry
