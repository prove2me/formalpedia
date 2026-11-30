-- Prove2me | Theorems.hex_d3.hex_8e.Thm_DirichletTransform_continuousOn_carlsonTKernel_carlsonAffineForm
-- name    : DirichletTransform.continuousOn_carlsonTKernel_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:31:08.746644+00:00
-- url     : https://prove2.me/theorems/d38eae6e-7c81-5e5c-afb1-2784a67143e0
-- title:
--   Dirichlet Transform: continuous On carlson TKernel carlson Affine Form
-- statement:
--   The T-kernel composed with Carlson's affine form is continuous on the simplex whenever
--   the convex hull of the variables avoids zero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L68-L75
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L68-L75

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.continuousOn_carlsonTKernel_carlsonAffineForm
    {z : ι → ℂ} (hz : z ∈ carlsonTVariableDomain) :
    ContinuousOn (fun u : ι → ℝ => carlsonTKernel (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι) := by sorry
