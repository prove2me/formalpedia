-- Prove2me | Theorems.hex_a0.hex_93.Thm_Gleason_IsQuadraticLike_zero
-- name    : Gleason.IsQuadraticLike.zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:25:53.137001+00:00
-- url     : https://prove2.me/theorems/a093ba40-ba21-4062-bbbd-4d2417c9b64c
-- title:
--   Is Quadratic Like: zero
-- statement:
--   `q 0 = 0`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L185-L187
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L185-L187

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

theorem Gleason.IsQuadraticLike.zero : q 0 = 0 := by sorry
