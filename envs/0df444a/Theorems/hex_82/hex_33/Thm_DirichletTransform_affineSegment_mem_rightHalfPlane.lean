-- Prove2me | Theorems.hex_82.hex_33.Thm_DirichletTransform_affineSegment_mem_rightHalfPlane
-- name    : DirichletTransform.affineSegment_mem_rightHalfPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:29:00.388054+00:00
-- url     : https://prove2.me/theorems/82331b15-28dd-5039-9748-b396c62e04f9
-- title:
--   Dirichlet Transform: affine Segment mem right Half Plane
-- statement:
--   The affine segment from `1` to a point in Carlson's right-half-plane domain remains in
--   that domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L18-L31
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L18-L31

module
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.affineSegment_mem_rightHalfPlane
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) (i : ι) :
    (1 - u : ℂ) + (u : ℂ) * z i ∈ carlsonRightHalfPlane := by sorry
