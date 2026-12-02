-- Prove2me | Theorems.hex_89.hex_46.Thm_SquareMaximality_Boundary_SpectralBound_toBoundaryDeterminantSeriesInputs
-- name    : SquareMaximality.Boundary.SpectralBound.toBoundaryDeterminantSeriesInputs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:57:52.573261+00:00
-- url     : https://prove2.me/theorems/89461b51-a385-5ec4-91e0-e72979e3be97
-- title:
--   Spectral Bound: to Boundary Determinant Series Inputs
-- statement:
--   The manuscript-facing determinant-series package now needs only the two
--   rooted-dual determinant identities: the spectral estimates, trace bridge, and
--   walk-entropy series are all supplied by proved theorems.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L319-L325
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L319-L325

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
import Theorems.hex_9e.hex_de.Thm_SquareMaximality_Boundary_DeterminantSeries_RefinedBoundaryDeterminantSeriesInputs_toBoundaryDeterminantSeriesInputs

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators

theorem SquareMaximality.Boundary.SpectralBound.toBoundaryDeterminantSeriesInputs
    {κ : ℝ} {R S : ℕ} {A : Finset Point}
    (d : DeterminantSeries.BoundaryDualDeterminantIdentities R S A)
    (walkEntropy : HasSum evenClosedWordTerm (Real.log 4 - κ)) :
    BoundaryDeterminantSeriesInputs κ R S A := by sorry
