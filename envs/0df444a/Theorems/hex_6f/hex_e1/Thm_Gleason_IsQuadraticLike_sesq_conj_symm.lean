-- Prove2me | Theorems.hex_6f.hex_e1.Thm_Gleason_IsQuadraticLike_sesq_conj_symm
-- name    : Gleason.IsQuadraticLike.sesq_conj_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:26:08.998645+00:00
-- url     : https://prove2.me/theorems/6fe16aa2-b3ad-4039-af69-3630a5cd0457
-- title:
--   Is Quadratic Like: sesq conj symm
-- statement:
--   **Conjugate symmetry:** `sesq q v u = conj (sesq q u v)`. The real part is symmetric
--   (`polar_symm`); the imaginary part flips because `q (v ± i·u) = q (u ∓ i·v)` (multiply by the
--   unit phase `∓i` and use `smul`). With `sesq_smul_right` this makes `sesq` conjugate-linear in
--   its *first* slot.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L330-L349
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L330-L349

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

theorem Gleason.IsQuadraticLike.sesq_conj_symm (u v : EuclideanSpace ℂ (Fin N)) :
    sesq q v u = (starRingEnd ℂ) (sesq q u v) := by sorry
