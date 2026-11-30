-- Prove2me | Theorems.hex_81.hex_b0.Thm_Gleason_IsQuadraticLike_sesq_zero_right
-- name    : Gleason.IsQuadraticLike.sesq_zero_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:14:48.604927+00:00
-- url     : https://prove2.me/theorems/81b0be6a-7c68-4c7b-811e-054157124ca6
-- title:
--   Is Quadratic Like: sesq zero right
-- statement:
--   `sesq q u 0 = 0`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L271-L272
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L271-L272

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
omit hq

theorem Gleason.IsQuadraticLike.sesq_zero_right (u : EuclideanSpace ℂ (Fin N)) : sesq q u 0 = 0 := by sorry
