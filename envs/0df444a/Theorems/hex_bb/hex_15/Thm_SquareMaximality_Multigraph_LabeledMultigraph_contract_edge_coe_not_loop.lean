-- Prove2me | Theorems.hex_bb.hex_15.Thm_SquareMaximality_Multigraph_LabeledMultigraph_contract_edge_coe_not_loop
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.contract_edge_coe_not_loop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:32.022977+00:00
-- url     : https://prove2.me/theorems/bb15aab5-99f8-59dd-a546-217a6b093037
-- title:
--   Labeled Multigraph: contract edge coe not loop
-- statement:
--   A surviving contraction edge is an original label not collapsed to a
--   loop.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L83-L86
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L83-L86

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)

theorem SquareMaximality.Multigraph.LabeledMultigraph.contract_edge_coe_not_loop (F : Finset E)
    (e : (G.contractWithLoops F).NonLoopEdge) :
    ¬(G.contractWithLoops F).IsLoop e.1 := by sorry
