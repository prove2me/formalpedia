-- Prove2me | Theorems.hex_9d.hex_b0.Thm_SquareMaximality_Boundary_DeterminantSeries_faceTraceTerm_sub_eq_positivePlacementTerm
-- name    : SquareMaximality.Boundary.DeterminantSeries.faceTraceTerm_sub_eq_positivePlacementTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:59.52538+00:00
-- url     : https://prove2.me/theorems/9db096fe-9b26-5077-8b3c-0cfcba197429
-- title:
--   Determinant Series: face Trace Term sub eq positive Placement Term
-- statement:
--   The proved trace bridge identifies the difference of the two normalized
--   trace terms pointwise.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L196-L202
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L196-L202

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

theorem SquareMaximality.Boundary.DeterminantSeries.faceTraceTerm_sub_eq_positivePlacementTerm
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    faceTraceTerm (faceIndices R S) n -
      faceTraceTerm (unmarkedFaces R S V) n =
        positivePlacementTerm R S V n := by sorry
