-- Prove2me | Theorems.hex_bc.hex_c6.Thm_DirichletTransform_sub_carlsonAffineForm_ne_zero
-- name    : DirichletTransform.sub_carlsonAffineForm_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:17.061455+00:00
-- url     : https://prove2.me/theorems/bcc6c8b3-4890-53ea-80e9-2cf6c4a2b4c9
-- title:
--   Dirichlet Transform: sub carlson Affine Form ne zero
-- statement:
--   The denominator in Carlson's resolvent is nonzero off the convex hull of `z`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L169-L175
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L169-L175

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

theorem DirichletTransform.sub_carlsonAffineForm_ne_zero {s : ℂ} {z : ι → ℂ} {u : ι → ℝ}
    (hs : s ∉ convexHull ℝ (Set.range z)) (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    s - carlsonAffineForm z u ≠ 0 := by sorry
