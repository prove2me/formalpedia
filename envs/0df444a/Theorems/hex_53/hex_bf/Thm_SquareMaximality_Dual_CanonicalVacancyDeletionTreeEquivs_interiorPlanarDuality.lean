-- Prove2me | Theorems.hex_53.hex_bf.Thm_SquareMaximality_Dual_CanonicalVacancyDeletionTreeEquivs_interiorPlanarDuality
-- name    : SquareMaximality.Dual.CanonicalVacancyDeletionTreeEquivs.interiorPlanarDuality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:59:27.911094+00:00
-- url     : https://prove2.me/theorems/53bf957a-8e80-53c4-a8c4-6e0c067798dc
-- title:
--   Canonical Vacancy Deletion Tree Equivs: interior Planar Duality
-- statement:
--   The same consolidated deletion family supplies each interior
--   planar-duality input.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1307-L1314
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1307-L1314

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

theorem SquareMaximality.Dual.CanonicalVacancyDeletionTreeEquivs.interiorPlanarDuality
    {A : Finset Point} {R S : ℕ}
    (d : CanonicalVacancyDeletionTreeEquivs A R S)
    (hR : 1 ≤ R) (hS : 1 ≤ S)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    InteriorPlanarDualityInput A R S i := by sorry
