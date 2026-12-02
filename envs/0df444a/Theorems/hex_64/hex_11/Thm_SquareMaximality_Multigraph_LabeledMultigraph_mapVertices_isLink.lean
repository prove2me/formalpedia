-- Prove2me | Theorems.hex_64.hex_11.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mapVertices_isLink
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_isLink
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:26.57816+00:00
-- url     : https://prove2.me/theorems/64111c9e-d7cb-5d60-85e4-0ca6dcecbe03
-- title:
--   Labeled Multigraph: map Vertices is Link
-- statement:
--   The Labeled Multigraph construction uses the map Vertices is Link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L29-L34
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L29-L34

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)

theorem SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_isLink (q : V → Q) (e : E) (u v : V)
    (h : G.IsLink e u v) :
    (G.mapVertices q).IsLink e (q u) (q v) := by sorry
