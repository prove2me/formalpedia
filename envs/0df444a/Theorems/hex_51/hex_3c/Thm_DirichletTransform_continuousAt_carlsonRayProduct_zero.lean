-- Prove2me | Theorems.hex_51.hex_3c.Thm_DirichletTransform_continuousAt_carlsonRayProduct_zero
-- name    : DirichletTransform.continuousAt_carlsonRayProduct_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:03:52.788621+00:00
-- url     : https://prove2.me/theorems/513c210e-e45d-5681-9bcc-4fb3bc6dc3e8
-- title:
--   Dirichlet Transform: continuous At carlson Ray Product zero
-- statement:
--   At zero every affine factor tends to one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L77-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L77-L83

module
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_64.hex_d6.Def_Carlson_R_SingleIntegral_PositiveRay
public import Mathlib.Analysis.MellinTransform
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Asymptotics
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.continuousAt_carlsonRayProduct_zero (c z : ι → ℂ) :
    ContinuousAt (carlsonRayProduct c z) 0 := by sorry
