-- Prove2me | Theorems.hex_6b.hex_92.Thm_Gleason_isStarProjection_rankOne
-- name    : Gleason.isStarProjection_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:36:16.842133+00:00
-- url     : https://prove2.me/theorems/6b92fc2d-12c1-457b-9397-647533b1ef75
-- title:
--   Gleason: is Star Projection rank One
-- statement:
--   `|v⟩⟨v|` is an orthogonal projection for every unit vector `v`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L141-L146
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L141-L146

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}

theorem Gleason.isStarProjection_rankOne {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) :
    IsStarProjection (rankOne v) := by sorry
