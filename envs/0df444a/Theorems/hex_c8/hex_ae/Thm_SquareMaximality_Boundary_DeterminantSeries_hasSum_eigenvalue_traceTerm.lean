-- Prove2me | Theorems.hex_c8.hex_ae.Thm_SquareMaximality_Boundary_DeterminantSeries_hasSum_eigenvalue_traceTerm
-- name    : SquareMaximality.Boundary.DeterminantSeries.hasSum_eigenvalue_traceTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:43.099971+00:00
-- url     : https://prove2.me/theorems/c8ae616a-81b9-593b-85f9-079e8dbdeda7
-- title:
--   Determinant Series: has Sum eigenvalue trace Term
-- statement:
--   Scalar logarithm series at one eigenvalue.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L62-L74
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L62-L74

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

theorem SquareMaximality.Boundary.DeterminantSeries.hasSum_eigenvalue_traceTerm {x : ℝ} (hx : |x| < 4) :
    HasSum (fun n : ℕ => x ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n + 1)))
      (-Real.log (1 - x / 4)) := by sorry
