-- Prove2me | Theorems.hex_ba.hex_6c.Thm_SquareMaximality_Dual_rectangleDual_exists_isLink_some_some_iff
-- name    : SquareMaximality.Dual.rectangleDual_exists_isLink_some_some_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:08.201579+00:00
-- url     : https://prove2.me/theorems/ba6c0837-1eb0-54fd-84a6-546b3f010c2d
-- title:
--   Dual: rectangle Dual exists is Link some some iff
-- statement:
--   Two bounded dual faces share a labelled edge exactly when their natural
--   coordinates have Manhattan distance one.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L209-L285
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L209-L285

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

theorem SquareMaximality.Dual.rectangleDual_exists_isLink_some_some_iff
    {r s : ℕ} (f g : BoundedFace r s) :
    (∃ e : RectangleEdge r s,
      (rectangleDual r s).IsLink e (some f) (some g)) ↔
      Boundary.natManhattanDist (f.1.1, f.2.1) (g.1.1, g.2.1) = 1 := by sorry
