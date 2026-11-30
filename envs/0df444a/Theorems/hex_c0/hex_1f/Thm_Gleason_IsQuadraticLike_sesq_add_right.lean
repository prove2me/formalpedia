-- Prove2me | Theorems.hex_c0.hex_1f.Thm_Gleason_IsQuadraticLike_sesq_add_right
-- name    : Gleason.IsQuadraticLike.sesq_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:26:04.951977+00:00
-- url     : https://prove2.me/theorems/c01f2f85-004b-480d-bbfc-956ab9515e99
-- title:
--   Is Quadratic Like: sesq add right
-- statement:
--   **Additivity of `sesq` in the second slot.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L285-L289
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L285-L289

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq

theorem Gleason.IsQuadraticLike.sesq_add_right (u v w : EuclideanSpace ℂ (Fin N)) :
    sesq q u (v + w) = sesq q u v + sesq q u w := by sorry
