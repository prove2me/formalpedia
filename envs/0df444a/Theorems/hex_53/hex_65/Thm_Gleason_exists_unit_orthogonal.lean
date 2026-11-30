-- Prove2me | Theorems.hex_53.hex_65.Thm_Gleason_exists_unit_orthogonal
-- name    : Gleason.exists_unit_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:08:55.794419+00:00
-- url     : https://prove2.me/theorems/53650b6d-d171-4ef7-90a7-a738e0fe1484
-- title:
--   Gleason: exists unit orthogonal
-- statement:
--   A unit vector of `ℝ³` has a unit orthogonal vector.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L139-L142
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L139-L142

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

theorem Gleason.exists_unit_orthogonal (s : EuclideanSpace ℝ (Fin 3)) :
    ∃ t : EuclideanSpace ℝ (Fin 3), ‖t‖ = 1 ∧ ⟪s, t⟫_ℝ = 0 := by sorry
