-- Prove2me | Theorems.hex_8a.hex_87.Thm_SquareMaximality_Boundary_SpectralBound_horizontalWeight_of_adjacent
-- name    : SquareMaximality.Boundary.SpectralBound.horizontalWeight_of_adjacent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:40.290155+00:00
-- url     : https://prove2.me/theorems/8a87dec1-8538-539d-bbbe-156276c5495f
-- title:
--   Spectral Bound: horizontal Weight of adjacent
-- statement:
--   The Spectral Bound construction uses the horizontal Weight of adjacent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L101-L135
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L101-L135

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators

theorem SquareMaximality.Boundary.SpectralBound.horizontalWeight_of_adjacent {R : ℕ} {z w : LatticePoint}
    (h : faceLattice.Adj z w) :
    horizontalWeight R w = directionWeight R z (latticeStep z w) := by sorry
