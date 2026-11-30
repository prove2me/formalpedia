-- Prove2me | Theorems.hex_9a.hex_d8.Thm_DirichletTransform_carlsonRSegment_mem_slitPlane
-- name    : DirichletTransform.carlsonRSegment_mem_slitPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:35.77706+00:00
-- url     : https://prove2.me/theorems/9ad86b29-842e-4e7d-b69e-21036018fa0b
-- title:
--   Dirichlet Transform: carlson RSegment mem slit Plane
-- statement:
--   Each factor of the single-integral kernel avoids the branch cut on the closed interval.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitPlane.lean#L52-L57
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitPlane.lean#L52-L57

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
set_option autoImplicit true
@[expose] public section
open Complex
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.carlsonRSegment_mem_slitPlane {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) (i : ι) :
    (1 - u : ℂ) + (u : ℂ) * z i ∈ slitPlane := by sorry
