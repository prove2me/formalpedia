-- Prove2me | Theorems.hex_4b.hex_b0.Thm_Gleason_IsQuadraticLike_sesq_eq_dotProduct
-- name    : Gleason.IsQuadraticLike.sesq_eq_dotProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:55.433692+00:00
-- url     : https://prove2.me/theorems/4bb0dac3-8388-4583-b627-035e55504950
-- title:
--   Is Quadratic Like: sesq eq dot Product
-- statement:
--   **`sesq` is the sesquilinear form of `polarMatrix`:** `sesq q u v = ⟨u, R v⟩`. Expand both
--   slots in the standard basis.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L412-L418
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L412-L418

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

theorem Gleason.IsQuadraticLike.sesq_eq_dotProduct (u v : EuclideanSpace ℂ (Fin N)) :
    sesq q u v = star (⇑u) ⬝ᵥ (polarMatrix q *ᵥ (⇑v)) := by sorry
