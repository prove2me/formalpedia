-- Prove2me | Theorems.hex_57.hex_8d.Thm_Gleason_IsQuadraticLike_eq_dotProduct
-- name    : Gleason.IsQuadraticLike.eq_dotProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:20:51.231689+00:00
-- url     : https://prove2.me/theorems/578d8abf-4af3-4f73-8cdd-3bd29590a635
-- title:
--   Is Quadratic Like: eq dot Product
-- statement:
--   ★ **`q` is the quadratic form of `polarMatrix q`:** `q v = ⟨v, R v⟩`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L421-L423
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L421-L423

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

theorem Gleason.IsQuadraticLike.eq_dotProduct (v : EuclideanSpace ℂ (Fin N)) :
    ((q v : ℝ) : ℂ) = star (⇑v) ⬝ᵥ (polarMatrix q *ᵥ (⇑v)) := by sorry
