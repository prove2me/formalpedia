-- Prove2me | Theorems.hex_bc.hex_96.Thm_SquareMaximality_Dual_det_rectangleDual_reducedLaplacian_eq_fourIminusAdjacency
-- name    : SquareMaximality.Dual.det_rectangleDual_reducedLaplacian_eq_fourIminusAdjacency
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:28.687612+00:00
-- url     : https://prove2.me/theorems/bc9656f3-634f-5607-94aa-f9efdaa2ce28
-- title:
--   Dual: det rectangle Dual reduced Laplacian eq four Iminus Adjacency
-- statement:
--   Determinant form of the full rectangular dual cofactor identification.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L721-L746
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L721-L746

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

theorem SquareMaximality.Dual.det_rectangleDual_reducedLaplacian_eq_fourIminusAdjacency
    (R S : ℕ) :
    ((Matrix.det ((rectangleDual (R + 1) (S + 1)).reducedLaplacian ℤ none) : ℤ) : ℝ) =
      Matrix.det
        (Boundary.fourIminusAdjacency (Boundary.faceIndices R S)) := by sorry
