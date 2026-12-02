-- Prove2me | Theorems.hex_9e.hex_de.Thm_SquareMaximality_Boundary_DeterminantSeries_RefinedBoundaryDeterminantSeriesInputs_toBoundaryDeterminantSeriesInputs
-- name    : SquareMaximality.Boundary.DeterminantSeries.RefinedBoundaryDeterminantSeriesInputs.toBoundaryDeterminantSeriesInputs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:26.251847+00:00
-- url     : https://prove2.me/theorems/9edea72e-e993-50a9-8b4c-acedc467f04c
-- title:
--   Refined Boundary Determinant Series Inputs: to Boundary Determinant Series Inputs
-- statement:
--   Constructor for the manuscript-facing boundary series package.  The
--   finite trace bridge and all analytic reindexing are theorem applications.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L342-L348
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L342-L348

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
open SquareMaximality.Boundary.DeterminantSeries.RefinedBoundaryDeterminantSeriesInputs
variable {κ : ℝ} {R S : ℕ} {A : Finset Point}

theorem SquareMaximality.Boundary.DeterminantSeries.RefinedBoundaryDeterminantSeriesInputs.toBoundaryDeterminantSeriesInputs
    (d : RefinedBoundaryDeterminantSeriesInputs R S A)
    (walkEntropy : HasSum evenClosedWordTerm (Real.log 4 - κ)) :
    BoundaryDeterminantSeriesInputs κ R S A := by sorry
