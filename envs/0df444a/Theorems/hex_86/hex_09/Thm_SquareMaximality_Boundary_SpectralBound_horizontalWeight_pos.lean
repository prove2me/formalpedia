-- Prove2me | Theorems.hex_86.hex_09.Thm_SquareMaximality_Boundary_SpectralBound_horizontalWeight_pos
-- name    : SquareMaximality.Boundary.SpectralBound.horizontalWeight_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:12.530516+00:00
-- url     : https://prove2.me/theorems/86098f79-454f-525d-b6c1-165fb1482ff7
-- title:
--   Spectral Bound: horizontal Weight pos
-- statement:
--   The Spectral Bound construction uses the horizontal Weight pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L35-L42
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L35-L42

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

theorem SquareMaximality.Boundary.SpectralBound.horizontalWeight_pos {R S : ℕ} {z : LatticePoint}
    (hz : z ∈ faceIndices R S) : 0 < horizontalWeight R z := by sorry
