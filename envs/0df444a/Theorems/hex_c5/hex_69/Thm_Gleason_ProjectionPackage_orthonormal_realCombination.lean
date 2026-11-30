-- Prove2me | Theorems.hex_c5.hex_69.Thm_Gleason_ProjectionPackage_orthonormal_realCombination
-- name    : Gleason.ProjectionPackage.orthonormal_realCombination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:32:08.990943+00:00
-- url     : https://prove2.me/theorems/c56943d7-2c8c-4876-884c-a89b8b07e7c3
-- title:
--   Projection Package: orthonormal real Combination
-- statement:
--   Transporting a real orthonormal family through a complex-orthonormal `e` gives a
--   complex-orthonormal family: `Gram = Bᴴ (Eᴴ E) B = Bᴴ B = 1`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L285-L305
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L285-L305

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

theorem Gleason.ProjectionPackage.orthonormal_realCombination {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {b : Fin k → EuclideanSpace ℝ (Fin k)} (hb : Orthonormal ℝ b) :
    Orthonormal ℂ fun j => realCombination e (b j) := by sorry
