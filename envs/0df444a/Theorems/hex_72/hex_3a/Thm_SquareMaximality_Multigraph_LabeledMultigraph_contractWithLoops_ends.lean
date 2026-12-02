-- Prove2me | Theorems.hex_72.hex_3a.Thm_SquareMaximality_Multigraph_LabeledMultigraph_contractWithLoops_ends
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.contractWithLoops_ends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:33.232933+00:00
-- url     : https://prove2.me/theorems/723acac4-5012-5012-a6d8-96260423df60
-- title:
--   Labeled Multigraph: contract With Loops ends
-- statement:
--   The Labeled Multigraph construction uses the contract With Loops ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L54-L56
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean#L54-L56

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)

theorem SquareMaximality.Multigraph.LabeledMultigraph.contractWithLoops_ends (F : Finset E) (e : E) :
    (G.contractWithLoops F).ends e = Sym2.map (G.contractionMap F) (G.ends e) := by sorry

attribute [defeq] SquareMaximality.Multigraph.LabeledMultigraph.contractWithLoops_ends
