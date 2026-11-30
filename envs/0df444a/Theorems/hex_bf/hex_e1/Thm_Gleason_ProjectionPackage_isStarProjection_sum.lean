-- Prove2me | Theorems.hex_bf.hex_e1.Thm_Gleason_ProjectionPackage_isStarProjection_sum
-- name    : Gleason.ProjectionPackage.isStarProjection_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:27:45.412855+00:00
-- url     : https://prove2.me/theorems/bfe1c539-65be-4b79-8f81-3d7286aad043
-- title:
--   Projection Package: is Star Projection sum
-- statement:
--   A finite sum of pairwise-orthogonal projections is a projection.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L214-L224
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L214-L224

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
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.isStarProjection_sum {ι : Type*} (P : ι → Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : ∀ i j, i ≠ j → P i * P j = 0) (s : Finset ι) :
    IsStarProjection (∑ i ∈ s, P i) := by sorry
