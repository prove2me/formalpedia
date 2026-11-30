-- Prove2me | Theorems.hex_79.hex_c8.Thm_Gleason_euclidean_sum_single
-- name    : Gleason.euclidean_sum_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:22.670178+00:00
-- url     : https://prove2.me/theorems/79c83c36-85f6-50dc-82c7-eaf5c17ec93d
-- title:
--   Gleason: euclidean sum single
-- statement:
--   **Standard-basis expansion in `EuclideanSpace`:** `v = ∑ᵢ vᵢ • eᵢ`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L401-L408
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L401-L408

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

theorem Gleason.euclidean_sum_single (v : EuclideanSpace ℂ (Fin N)) :
    ∑ i, (v i) • (EuclideanSpace.single i (1:ℂ)) = v := by sorry
