-- Prove2me | Theorems.hex_8a.hex_23.Thm_Gleason_IsQuadraticLike_sesq_smul_real_right
-- name    : Gleason.IsQuadraticLike.sesq_smul_real_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:15:40.063799+00:00
-- url     : https://prove2.me/theorems/8a23684d-9d6e-4a30-895b-18ee77f48d75
-- title:
--   Is Quadratic Like: sesq smul real right
-- statement:
--   **Real homogeneity of `sesq` in the second slot.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L292-L298
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L292-L298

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

theorem Gleason.IsQuadraticLike.sesq_smul_real_right (t : ℝ) (u v : EuclideanSpace ℂ (Fin N)) :
    sesq q u (((t : ℝ) : ℂ) • v) = (t : ℂ) * sesq q u v := by sorry
