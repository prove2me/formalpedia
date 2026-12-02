-- Prove2me | Theorems.hex_87.hex_ab.Thm_SquareMaximality_Dual_map_rectangleDualFaceLaplacianInt
-- name    : SquareMaximality.Dual.map_rectangleDualFaceLaplacianInt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:26.117538+00:00
-- url     : https://prove2.me/theorems/87abec77-67e2-5fa3-9fe9-37d344eb0f12
-- title:
--   Dual: map rectangle Dual Face Laplacian Int
-- statement:
--   Casting the reindexed integer dual cofactor to the reals gives exactly
--   the matrix used by the boundary determinant series.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L708-L718
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L708-L718

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph

theorem SquareMaximality.Dual.map_rectangleDualFaceLaplacianInt (R S : ℕ) :
    (Int.castRingHom ℝ).mapMatrix (rectangleDualFaceLaplacianInt R S) =
      Boundary.fourIminusAdjacency (Boundary.faceIndices R S) := by sorry
