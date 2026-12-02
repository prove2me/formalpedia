-- Prove2me | Theorems.hex_54.hex_eb.Thm_SquareMaximality_Dual_interiorPlanarDualityOfInteriorDeletion
-- name    : SquareMaximality.Dual.interiorPlanarDualityOfInteriorDeletion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:03:34.323777+00:00
-- url     : https://prove2.me/theorems/54ebac12-1919-5a3a-8aea-e76804d893d2
-- title:
--   Dual: interior Planar Duality Of Interior Deletion
-- statement:
--   Completion-facing interior planar-duality inputs from the same interior
--   deletion family.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/CanonicalVacancyDeletion.lean#L281-L291
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/CanonicalVacancyDeletion.lean#L281-L291

import Definitions.hex_f0.hex_68.Def_SquareMaximality_Dual_PlanarMinorConstruction
import Definitions.hex_2e.hex_c0.Def_SquareMaximality_Dual_CanonicalVacancyDeletion
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section

theorem SquareMaximality.Dual.interiorPlanarDualityOfInteriorDeletion
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {A : Finset Point}
    (hInterior : ∀ i, VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i))
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    InteriorPlanarDualityInput A R S i := by sorry
