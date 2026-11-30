-- Prove2me | Theorems.hex_c4.hex_f8.Thm_Gleason_sum_vecMulVec_eq_colMatrix_mul
-- name    : Gleason.sum_vecMulVec_eq_colMatrix_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:36:27.862775+00:00
-- url     : https://prove2.me/theorems/c4f8b7ea-018c-421b-b043-80a1ec59d1a2
-- title:
--   Gleason: sum vec Mul Vec eq col Matrix mul
-- statement:
--   `∑ᵢ |eᵢ⟩⟨eᵢ| = E Eᴴ`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L101-L104
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L101-L104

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

theorem Gleason.sum_vecMulVec_eq_colMatrix_mul (e : Fin k → EuclideanSpace 𝕜 (Fin N)) :
    ∑ i, vecMulVec (⇑(e i)) (star ⇑(e i)) = colMatrix e * (colMatrix e)ᴴ := by sorry
