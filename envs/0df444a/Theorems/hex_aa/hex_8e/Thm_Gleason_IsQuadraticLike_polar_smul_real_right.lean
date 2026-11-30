-- Prove2me | Theorems.hex_aa.hex_8e.Thm_Gleason_IsQuadraticLike_polar_smul_real_right
-- name    : Gleason.IsQuadraticLike.polar_smul_real_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:15:24.160752+00:00
-- url     : https://prove2.me/theorems/aa8e94ca-4963-4194-b934-84a72dd1c0d0
-- title:
--   Is Quadratic Like: polar smul real right
-- statement:
--   Real homogeneity of `polar` in the second slot (by symmetry).
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L280-L282
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L280-L282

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

theorem Gleason.IsQuadraticLike.polar_smul_real_right (t : ℝ) (u v : EuclideanSpace ℂ (Fin N)) :
    polar q u (((t : ℝ) : ℂ) • v) = t * polar q u v := by sorry
