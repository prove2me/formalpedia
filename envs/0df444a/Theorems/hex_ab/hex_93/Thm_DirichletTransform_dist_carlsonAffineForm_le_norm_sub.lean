-- Prove2me | Theorems.hex_ab.hex_93.Thm_DirichletTransform_dist_carlsonAffineForm_le_norm_sub
-- name    : DirichletTransform.dist_carlsonAffineForm_le_norm_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:30.262562+00:00
-- url     : https://prove2.me/theorems/ab932edb-06c2-4a49-beef-e8b93bd21bbe
-- title:
--   Dirichlet Transform: dist carlson Affine Form le norm sub
-- statement:
--   Moving the node vector moves every simplex affine combination by at most the supremum-norm
--   distance between the node vectors.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L71-L81
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L71-L81

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.dist_carlsonAffineForm_le_norm_sub (z w : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    dist (carlsonAffineForm w u) (carlsonAffineForm z u) ≤ ‖w - z‖ := by sorry
