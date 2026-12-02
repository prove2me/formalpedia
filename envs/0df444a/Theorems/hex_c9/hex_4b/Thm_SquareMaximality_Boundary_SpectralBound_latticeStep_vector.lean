-- Prove2me | Theorems.hex_c9.hex_4b.Thm_SquareMaximality_Boundary_SpectralBound_latticeStep_vector
-- name    : SquareMaximality.Boundary.SpectralBound.latticeStep_vector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:12.331156+00:00
-- url     : https://prove2.me/theorems/c94b71de-9bba-5652-8da2-ffd8760e2a94
-- title:
--   Spectral Bound: lattice Step vector
-- statement:
--   The Spectral Bound construction uses the lattice Step vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L76-L81
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L76-L81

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

theorem SquareMaximality.Boundary.SpectralBound.latticeStep_vector {z w : LatticePoint}
    (h : faceLattice.Adj z w) :
    (latticeStep z w).vector =
      latticePointToPoint w - latticePointToPoint z := by sorry
