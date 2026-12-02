-- Prove2me | Theorems.hex_77.hex_ac.Thm_SquareMaximality_Boundary_SpectralBound_sum_neighbor_horizontalWeight_le
-- name    : SquareMaximality.Boundary.SpectralBound.sum_neighbor_horizontalWeight_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:53.803156+00:00
-- url     : https://prove2.me/theorems/77aca6ce-23f7-5b40-9beb-438b84fb130f
-- title:
--   Spectral Bound: sum neighbor horizontal Weight le
-- statement:
--   The total barrier weight of the neighbors present in any induced
--   subgraph is strictly less than four times the central weight.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L139-L172
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L139-L172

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

theorem SquareMaximality.Boundary.SpectralBound.sum_neighbor_horizontalWeight_le
    {R S : ℕ} {U : Finset LatticePoint}
    (hU : U ⊆ faceIndices R S) (z : {p // p ∈ U}) :
    ∑ w ∈ (faceGraph U).neighborFinset z, horizontalWeight R w.1 ≤
      4 * horizontalWeight R z.1 - 2 := by sorry
