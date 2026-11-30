-- Prove2me | Theorems.hex_d1.hex_9a.Thm_DirichletTransform_norm_carlsonAffineForm_le_pi_norm
-- name    : DirichletTransform.norm_carlsonAffineForm_le_pi_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:43.141221+00:00
-- url     : https://prove2.me/theorems/d19af429-1251-51ab-b123-ea674182b141
-- title:
--   Dirichlet Transform: norm carlson Affine Form le pi norm
-- statement:
--   A simplex affine combination is bounded by the supremum norm of its nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L84-L89
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L84-L89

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

theorem DirichletTransform.norm_carlsonAffineForm_le_pi_norm (z : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    ‖carlsonAffineForm z u‖ ≤ ‖z‖ := by sorry
