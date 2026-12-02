-- Prove2me | Theorems.hex_9f.hex_e1.Thm_SquareMaximality_Boundary_DeterminantSeries_trace_pow_eq_sum_eigenvalues_pow
-- name    : SquareMaximality.Boundary.DeterminantSeries.trace_pow_eq_sum_eigenvalues_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:55.35778+00:00
-- url     : https://prove2.me/theorems/9fe1a10c-c907-5608-a16b-311d93ab7a8c
-- title:
--   Determinant Series: trace pow eq sum eigenvalues pow
-- statement:
--   Spectral decomposition computes every trace power.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L38-L59
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L38-L59

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.DeterminantSeries
open scoped BigOperators

theorem SquareMaximality.Boundary.DeterminantSeries.trace_pow_eq_sum_eigenvalues_pow {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (n : ℕ) :
    Matrix.trace (A ^ n) = ∑ i, hA.eigenvalues i ^ n := by sorry
