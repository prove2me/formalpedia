-- Prove2me | Theorems.hex_64.hex_64.Thm_Gleason_IsQuadraticLike_sesq_smul_I_right
-- name    : Gleason.IsQuadraticLike.sesq_smul_I_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:15:52.748045+00:00
-- url     : https://prove2.me/theorems/64645257-8a7a-446a-8cb8-37af7c6452bc
-- title:
--   Is Quadratic Like: sesq smul I right
-- statement:
--   **`sesq q u (i • v) = i · sesq q u v`** — pure algebra of the polarisation formula
--   (`i·(i·v) = −v`), no additivity needed.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L303-L311
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L303-L311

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

theorem Gleason.IsQuadraticLike.sesq_smul_I_right (u v : EuclideanSpace ℂ (Fin N)) :
    sesq q u (Complex.I • v) = Complex.I * sesq q u v := by sorry
