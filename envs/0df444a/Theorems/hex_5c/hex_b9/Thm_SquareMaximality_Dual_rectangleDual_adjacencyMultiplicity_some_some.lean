-- Prove2me | Theorems.hex_5c.hex_b9.Thm_SquareMaximality_Dual_rectangleDual_adjacencyMultiplicity_some_some
-- name    : SquareMaximality.Dual.rectangleDual_adjacencyMultiplicity_some_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:12.063284+00:00
-- url     : https://prove2.me/theorems/5cb9c4c7-3fd1-57bb-ac8c-a95c5d9135dd
-- title:
--   Dual: rectangle Dual adjacency Multiplicity some some
-- statement:
--   The loop-free adjacency multiplicity on bounded dual faces is precisely
--   the square-lattice adjacency indicator.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L413-L423
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L413-L423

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

theorem SquareMaximality.Dual.rectangleDual_adjacencyMultiplicity_some_some
    {r s : ℕ} (f g : BoundedFace r s) :
    (rectangleDual r s).adjacencyMultiplicity (some f) (some g) =
      if Boundary.natManhattanDist (f.1.1, f.2.1) (g.1.1, g.2.1) = 1
      then 1 else 0 := by sorry
