-- Prove2me | Theorems.hex_a7.hex_e6.Thm_Gleason_IsQuadraticLike_sesq_sum_left
-- name    : Gleason.IsQuadraticLike.sesq_sum_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:28.826711+00:00
-- url     : https://prove2.me/theorems/a7e63443-e6d2-44a4-893e-1439b9e7a67a
-- title:
--   Is Quadratic Like: sesq sum left
-- statement:
--   **`sesq` is conjugate-linear over finite sums in the first slot.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L383-L390
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L383-L390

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

theorem Gleason.IsQuadraticLike.sesq_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (e : ι → EuclideanSpace ℂ (Fin N)) (w : EuclideanSpace ℂ (Fin N)) :
    sesq q (∑ i ∈ s, c i • e i) w = ∑ i ∈ s, (starRingEnd ℂ) (c i) * sesq q (e i) w := by sorry
