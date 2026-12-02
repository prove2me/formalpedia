-- Prove2me | Theorems.hex_c7.hex_86.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_eq_natCard
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_eq_natCard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:26:37.86419+00:00
-- url     : https://prove2.me/theorems/c7861db2-a316-587f-9dd3-888b5b4013f7
-- title:
--   Labeled Multigraph: containment Count eq nat Card
-- statement:
--   The Labeled Multigraph construction uses the containment Count eq nat Card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/ContractionTrees.lean#L690-L696
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/ContractionTrees.lean#L690-L696

import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqEdge
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqVertex

theorem SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_eq_natCard [Fintype V] [Fintype E] (F : Finset E) :
    G.containmentCount F = Nat.card {T : G.SpanningTree // F ⊆ T.1} := by sorry
