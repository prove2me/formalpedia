-- Prove2me | Theorems.hex_b1.hex_f6.Thm_Gleason_colMatrix_mul_conjTranspose_of_orthonormalBasis
-- name    : Gleason.colMatrix_mul_conjTranspose_of_orthonormalBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:36:14.635321+00:00
-- url     : https://prove2.me/theorems/b1f6ad59-7b6d-576d-869c-ad6dba015843
-- title:
--   Gleason: col Matrix mul conj Transpose of orthonormal Basis
-- statement:
--   An orthonormal basis has `E Eᴴ = 1` as well (square matrices).
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L89-L92
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L89-L92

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
variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}

theorem Gleason.colMatrix_mul_conjTranspose_of_orthonormalBasis
    (b : OrthonormalBasis (Fin N) 𝕜 (EuclideanSpace 𝕜 (Fin N))) :
    colMatrix b * (colMatrix b)ᴴ = 1 := by sorry
