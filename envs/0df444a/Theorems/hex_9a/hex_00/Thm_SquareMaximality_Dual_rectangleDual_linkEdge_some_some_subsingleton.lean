-- Prove2me | Theorems.hex_9a.hex_00.Thm_SquareMaximality_Dual_rectangleDual_linkEdge_some_some_subsingleton
-- name    : SquareMaximality.Dual.rectangleDual_linkEdge_some_some_subsingleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:12.095384+00:00
-- url     : https://prove2.me/theorems/9a00243c-d5b3-5866-a0a2-a52b4241d5a6
-- title:
--   Dual: rectangle Dual link Edge some some subsingleton
-- statement:
--   There is at most one rectangular primal label between two bounded dual
--   faces.  (Parallel labels occur only between a boundary face and the exterior.)
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L309-L386
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L309-L386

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

theorem SquareMaximality.Dual.rectangleDual_linkEdge_some_some_subsingleton
    {r s : ℕ} (f g : BoundedFace r s) :
    Subsingleton ((rectangleDual r s).LinkEdge (some f) (some g)) := by sorry
