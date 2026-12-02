-- Prove2me | Theorems.hex_ca.hex_e0.Thm_SquareMaximality_Boundary_DeterminantSeries_hasSum_evenPlacementTerm
-- name    : SquareMaximality.Boundary.DeterminantSeries.hasSum_evenPlacementTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:25.565598+00:00
-- url     : https://prove2.me/theorems/cae04219-a508-5193-a799-2aedeff9f7f0
-- title:
--   Determinant Series: has Sum even Placement Term
-- statement:
--   The full proved determinant-series reduction, still expressed in terms
--   of the two face determinants.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L274-L284
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L274-L284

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

theorem SquareMaximality.Boundary.DeterminantSeries.hasSum_evenPlacementTerm
    (R S : ℕ) (V : Finset LatticePoint)
    (hfull : FaceAdjacencySpectralBound (faceIndices R S))
    (hunmarked : FaceAdjacencySpectralBound (unmarkedFaces R S V)) :
    HasSum (evenPlacementTerm R S V)
      ((markedFaces R S V).card * Real.log 4 -
        (Real.log (Matrix.det (fourIminusAdjacency (faceIndices R S))) -
          Real.log (Matrix.det
            (fourIminusAdjacency (unmarkedFaces R S V))))) := by sorry
