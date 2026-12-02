-- Prove2me | Theorems.hex_b9.hex_9c.Thm_SquareMaximality_Boundary_DeterminantSeries_hasSum_traceTerm_eq_card_log_four_sub_log_det
-- name    : SquareMaximality.Boundary.DeterminantSeries.hasSum_traceTerm_eq_card_log_four_sub_log_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:09.569809+00:00
-- url     : https://prove2.me/theorems/b99c96bf-7f6c-5ade-9d4a-edea0f7e46a7
-- title:
--   Determinant Series: has Sum trace Term eq card log four sub log det
-- statement:
--   Equation `log-determinant`: the rooted face-adjacency determinant has
--   the trace expansion, provided only the sharp spectral bound.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L129-L163
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L129-L163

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

theorem SquareMaximality.Boundary.DeterminantSeries.hasSum_traceTerm_eq_card_log_four_sub_log_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hspec : ∀ i, |hA.eigenvalues i| < 4) :
    HasSum (matrixTraceTerm A)
      ((Fintype.card ι : ℝ) * Real.log 4 -
        Real.log (Matrix.det ((4 : ℝ) • (1 : Matrix ι ι ℝ) - A))) := by sorry
