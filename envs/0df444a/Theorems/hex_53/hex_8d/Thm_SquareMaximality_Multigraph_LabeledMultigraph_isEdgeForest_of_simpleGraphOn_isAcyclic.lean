-- Prove2me | Theorems.hex_53.hex_8d.Thm_SquareMaximality_Multigraph_LabeledMultigraph_isEdgeForest_of_simpleGraphOn_isAcyclic
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.isEdgeForest_of_simpleGraphOn_isAcyclic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:59:01.206236+00:00
-- url     : https://prove2.me/theorems/538d2945-6422-5173-bd32-64747b21b8eb
-- title:
--   Labeled Multigraph: is Edge Forest of simple Graph On is Acyclic
-- statement:
--   A loopless labelled set with no parallel selected labels is a graphic
--   forest as soon as its selected underlying simple graph is acyclic.  The proof
--   identifies the set with the canonical chosen labelled spanning forest above.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L503-L542
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L503-L542

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} [Fintype V] [Fintype E]
variable (G : LabeledMultigraph V E)

theorem SquareMaximality.Multigraph.LabeledMultigraph.isEdgeForest_of_simpleGraphOn_isAcyclic
    (hG : G.Connected) {F : Finset E}
    (hloop : ∀ e ∈ F, ¬G.IsLoop e)
    (hends : ∀ e ∈ F, ∀ d ∈ F, G.ends e = G.ends d → e = d)
    (hacyc : (G.simpleGraphOn (F : Set E)).IsAcyclic) :
    G.IsEdgeForest F := by sorry
