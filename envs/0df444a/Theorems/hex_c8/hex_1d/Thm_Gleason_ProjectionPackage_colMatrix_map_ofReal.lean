-- Prove2me | Theorems.hex_c8.hex_1d.Thm_Gleason_ProjectionPackage_colMatrix_map_ofReal
-- name    : Gleason.ProjectionPackage.colMatrix_map_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:47:24.682281+00:00
-- url     : https://prove2.me/theorems/c81d25f1-e8aa-43b7-8531-bd90ce550ff7
-- title:
--   Projection Package: col Matrix map of Real
-- statement:
--   The complex column matrix of a real vector family.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L277-L281
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L277-L281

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

theorem Gleason.ProjectionPackage.colMatrix_map_ofReal {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin k)) :
    colMatrix (fun j => WithLp.toLp 2 fun i => ((b j i : ℝ) : ℂ))
      = (colMatrix b).map ((↑) : ℝ → ℂ) := by sorry
