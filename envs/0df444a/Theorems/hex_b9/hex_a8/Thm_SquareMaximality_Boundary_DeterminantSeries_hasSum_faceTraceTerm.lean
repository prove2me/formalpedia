-- Prove2me | Theorems.hex_b9.hex_a8.Thm_SquareMaximality_Boundary_DeterminantSeries_hasSum_faceTraceTerm
-- name    : SquareMaximality.Boundary.DeterminantSeries.hasSum_faceTraceTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:53.042911+00:00
-- url     : https://prove2.me/theorems/b9a8b290-a3da-53be-9d47-8c62b87b9b4e
-- title:
--   Determinant Series: has Sum face Trace Term
-- statement:
--   Concrete rooted face-adjacency form of equation `log-determinant`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L175-L186
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L175-L186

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

theorem SquareMaximality.Boundary.DeterminantSeries.hasSum_faceTraceTerm
    (U : Finset LatticePoint) (hspec : FaceAdjacencySpectralBound U) :
    HasSum (faceTraceTerm U)
      ((U.card : ℝ) * Real.log 4 -
        Real.log (Matrix.det (fourIminusAdjacency U))) := by sorry
