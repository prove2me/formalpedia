-- Prove2me | Theorems.hex_7c.hex_99.Thm_SquareMaximality_Dual_interiorPlanarDualityInputOfDeletionComplementLawsAndForestReach
-- name    : SquareMaximality.Dual.interiorPlanarDualityInputOfDeletionComplementLawsAndForestReach
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:58:48.892048+00:00
-- url     : https://prove2.me/theorems/7c99ffc6-02eb-5a5a-9939-9ccd9057f549
-- title:
--   Dual: interior Planar Duality Input Of Deletion Complement Laws And Forest Reach
-- statement:
--   Construct all per-tree interior planar-duality count identities from the
--   same rectangle/deletion complement family.  The hypotheses on each explicit
--   face-star block are purely the forest and component-spanning facts.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L848-L874
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L848-L874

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

theorem SquareMaximality.Dual.interiorPlanarDualityInputOfDeletionComplementLawsAndForestReach
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (hRectangle : RectangleTreeComplementLaw (R + 1) (S + 1))
    (hDeletion : VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i))
    (hForest : ∀ j, (rectangleDual (R + 1) (S + 1)).IsEdgeForest
      (interiorEventBlock R S A i j))
    (hReach : ∀ j,
      ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (interiorEventBlock R S A i j :
          Set (RectangleEdge (R + 1) (S + 1)))).Reachable =
      ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (vacancyDualEdges (canonicalInteriorPrimal R S A i) :
          Set (RectangleEdge (R + 1) (S + 1)))).Reachable) :
    InteriorPlanarDualityInput A R S i := by sorry
