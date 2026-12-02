-- Prove2me | Theorems.hex_71.hex_91.Thm_SquareMaximality_Dual_interiorPlanarDualityInputOfVacancyDeletionTreeEquiv
-- name    : SquareMaximality.Dual.interiorPlanarDualityInputOfVacancyDeletionTreeEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:58:55.585333+00:00
-- url     : https://prove2.me/theorems/7191cfda-6b7e-549d-ae1c-ca803103d72e
-- title:
--   Dual: interior Planar Duality Input Of Vacancy Deletion Tree Equiv
-- statement:
--   For a nondegenerate rectangle, a single interior deletion equivalence is
--   the only remaining input for its complete planar-duality event family.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1293-L1303
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1293-L1303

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

theorem SquareMaximality.Dual.interiorPlanarDualityInputOfVacancyDeletionTreeEquiv
    (R S : ℕ) (A : Finset Point)
    (hR : 1 ≤ R) (hS : 1 ≤ S)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (hDeletion : VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i)) :
    InteriorPlanarDualityInput A R S i := by sorry
