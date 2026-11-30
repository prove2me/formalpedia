-- Prove2me | Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
-- name    : DirichletTransform.carlsonRightHalfPlane_subset_slitPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:16.794345+00:00
-- url     : https://prove2.me/theorems/50691f00-ef63-415a-8fbc-2ebf20190e74
-- title:
--   Dirichlet Transform: carlson Right Half Plane subset slit Plane
-- statement:
--   The right half-plane is contained in Mathlib's principal-branch slit plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L55-L58
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L55-L58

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

theorem DirichletTransform.carlsonRightHalfPlane_subset_slitPlane : carlsonRightHalfPlane ⊆ slitPlane := by sorry
