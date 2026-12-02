-- Prove2me | Theorems.hex_5e.hex_99.Thm_SquareMaximality_Boundary_DeterminantSeries_hasSum_matrixTraceTerm
-- name    : SquareMaximality.Boundary.DeterminantSeries.hasSum_matrixTraceTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:09.679381+00:00
-- url     : https://prove2.me/theorems/5e99ce54-dd5c-50bc-bc69-6b5bbd9aee9b
-- title:
--   Determinant Series: has Sum matrix Trace Term
-- statement:
--   Absolute spectral control below `4` gives the complete positive-length
--   trace series.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L90-L103
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L90-L103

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

theorem SquareMaximality.Boundary.DeterminantSeries.hasSum_matrixTraceTerm {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hspec : ∀ i, |hA.eigenvalues i| < 4) :
    HasSum (matrixTraceTerm A)
      (∑ i, -Real.log (1 - hA.eigenvalues i / 4)) := by sorry
