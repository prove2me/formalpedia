-- Prove2me | Theorems.hex_a1.hex_97.Thm_Gleason_exists_lt_sphereInf_add
-- name    : Gleason.exists_lt_sphereInf_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:54:06.372837+00:00
-- url     : https://prove2.me/theorems/a197025c-4339-40e3-b38a-affef4224d2d
-- title:
--   Gleason: exists lt sphere Inf add
-- statement:
--   Values of `f` come within any `δ > 0` of `sphereInf f`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L327-L331
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L327-L331

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}

theorem Gleason.exists_lt_sphereInf_add {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ f u < sphereInf f + δ := by sorry
