-- Prove2me | Theorems.hex_94.hex_70.Thm_Gleason_trace_mul_isHermitian_real
-- name    : Gleason.trace_mul_isHermitian_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:42:26.241568+00:00
-- url     : https://prove2.me/theorems/94701744-6be9-4fc3-9b79-d0e0a35922ba
-- title:
--   Gleason: trace mul is Hermitian real
-- statement:
--   **The trace of a product of two Hermitian matrices is real.** `conj Tr(A·B) = Tr(B·A) =
--   Tr(A·B)`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L457-L463
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L457-L463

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

theorem Gleason.trace_mul_isHermitian_real {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (starRingEnd ℂ) ((A * B).trace) = (A * B).trace := by sorry
