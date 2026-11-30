-- Prove2me | Theorems.hex_59.hex_75.Thm_DirichletTransform_mem_convexHull_range_iff_carlsonAffineForm
-- name    : DirichletTransform.mem_convexHull_range_iff_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:27.714973+00:00
-- url     : https://prove2.me/theorems/5975168d-d0cd-5293-919e-4a6a14cec6af
-- title:
--   Dirichlet Transform: mem convex Hull range iff carlson Affine Form
-- statement:
--   The convex hull of the nodes is exactly the image of the intrinsic simplex
--   under Carlson's affine form, including for empty index types.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L123-L167
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L123-L167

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

theorem DirichletTransform.mem_convexHull_range_iff_carlsonAffineForm (z : ι → ℂ) (x : ℂ) :
    x ∈ convexHull ℝ (Set.range z) ↔
      ∃ u : Convexity.StdSimplex ℝ ι, carlsonAffineForm z u.coordinates = x := by sorry
