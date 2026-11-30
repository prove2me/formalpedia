-- Prove2me | Theorems.hex_b9.hex_b0.Thm_Gleason_IsQuadraticLike_polar_zero_left
-- name    : Gleason.IsQuadraticLike.polar_zero_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:11:07.5842+00:00
-- url     : https://prove2.me/theorems/b9b09085-8ed3-4b94-865f-87816a5208a4
-- title:
--   Is Quadratic Like: polar zero left
-- statement:
--   `polar q 0 v = q v − q (−v) = 0`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L200-L201
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L200-L201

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

theorem Gleason.IsQuadraticLike.polar_zero_left (v : EuclideanSpace ℂ (Fin N)) : polar q 0 v = 0 := by sorry
