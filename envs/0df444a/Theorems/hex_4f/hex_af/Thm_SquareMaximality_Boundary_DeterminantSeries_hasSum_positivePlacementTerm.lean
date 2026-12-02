-- Prove2me | Theorems.hex_4f.hex_af.Thm_SquareMaximality_Boundary_DeterminantSeries_hasSum_positivePlacementTerm
-- name    : SquareMaximality.Boundary.DeterminantSeries.hasSum_positivePlacementTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:12.311968+00:00
-- url     : https://prove2.me/theorems/4fafea9f-46f1-5d86-98dc-0b557db599d9
-- title:
--   Determinant Series: has Sum positive Placement Term
-- statement:
--   Subtract the two proved face log-determinant series.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L205-L229
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L205-L229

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

theorem SquareMaximality.Boundary.DeterminantSeries.hasSum_positivePlacementTerm
    (R S : ℕ) (V : Finset LatticePoint)
    (hfull : FaceAdjacencySpectralBound (faceIndices R S))
    (hunmarked : FaceAdjacencySpectralBound (unmarkedFaces R S V)) :
    HasSum (positivePlacementTerm R S V)
      ((markedFaces R S V).card * Real.log 4 -
        (Real.log (Matrix.det (fourIminusAdjacency (faceIndices R S))) -
          Real.log (Matrix.det
            (fourIminusAdjacency (unmarkedFaces R S V))))) := by sorry
