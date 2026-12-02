-- Prove2me | Theorems.hex_c2.hex_f3.Thm_SquareMaximality_Multigraph_LabeledMultigraph_spanningForestLabel_injective
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.spanningForestLabel_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:59:02.670449+00:00
-- url     : https://prove2.me/theorems/c2f31862-4036-5086-b636-3d9f43bb4703
-- title:
--   Labeled Multigraph: spanning Forest Label injective
-- statement:
--   The Labeled Multigraph construction uses the spanning Forest Label injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L350-L355
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L350-L355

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
omit [Fintype V] [Fintype E]

theorem SquareMaximality.Multigraph.LabeledMultigraph.spanningForestLabel_injective (X : Finset E) :
    Function.Injective (G.spanningForestLabel X) := by sorry
