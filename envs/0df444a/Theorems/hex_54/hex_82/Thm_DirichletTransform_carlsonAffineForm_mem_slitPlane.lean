-- Prove2me | Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane
-- name    : DirichletTransform.carlsonAffineForm_mem_slitPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:11.951459+00:00
-- url     : https://prove2.me/theorems/54828419-1376-581f-8bb4-248220fd9ed0
-- title:
--   Dirichlet Transform: carlson Affine Form mem slit Plane
-- statement:
--   On the Carlson variable domain, the affine kernel lies in the principal-branch slit plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L61-L64
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L61-L64

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonAffineForm_mem_slitPlane {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    carlsonAffineForm z u ∈ slitPlane := by sorry
