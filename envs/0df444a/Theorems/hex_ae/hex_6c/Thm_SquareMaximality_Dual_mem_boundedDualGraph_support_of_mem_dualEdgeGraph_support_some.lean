-- Prove2me | Theorems.hex_ae.hex_6c.Thm_SquareMaximality_Dual_mem_boundedDualGraph_support_of_mem_dualEdgeGraph_support_some
-- name    : SquareMaximality.Dual.mem_boundedDualGraph_support_of_mem_dualEdgeGraph_support_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:59:02.713708+00:00
-- url     : https://prove2.me/theorems/ae6c828a-ca54-5bc3-ab94-6679797ec95f
-- title:
--   Dual: mem bounded Dual Graph support of mem dual Edge Graph support some
-- statement:
--   A bounded face in the support of the full selected dual graph for an
--   interior component lies in the bounded face-star support.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1096-L1111
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1096-L1111

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section

theorem SquareMaximality.Dual.mem_boundedDualGraph_support_of_mem_dualEdgeGraph_support_some
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (f : BoundedFace (R + 1) (S + 1))
    (hf : some f ∈
      (dualEdgeGraph (canonicalInteriorPrimal R S A i)).support) :
    f ∈ (boundedDualGraph (canonicalInteriorPrimal R S A i)).support := by sorry
