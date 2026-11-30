-- Prove2me | Theorems.hex_4d.hex_d8.Thm_DirichletTransform_carlsonRayProduct_eq_scaled
-- name    : DirichletTransform.carlsonRayProduct_eq_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:00:53.883315+00:00
-- url     : https://prove2.me/theorems/4dd8160e-3ae6-5317-9ef2-200006738971
-- title:
--   Dirichlet Transform: carlson Ray Product eq scaled
-- statement:
--   Extracting the positive real scale from each affine factor is branch-safe.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L28-L47
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L28-L47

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

theorem DirichletTransform.carlsonRayProduct_eq_scaled (c : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) {x : ℝ} (hx : 0 < x) :
    carlsonRayProduct c z x = (x : ℂ) ^ (∑ i, c i) *
      ∏ i, ((x : ℂ)⁻¹ + z i) ^ (c i) := by sorry
