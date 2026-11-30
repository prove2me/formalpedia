-- Prove2me | Theorems.hex_aa.hex_4f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollarAssignmentCompose_combinedGlobalVector_left
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.combinedGlobalVector_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:51.503961+00:00
-- url     : https://prove2.me/theorems/aa4ffbd5-66e1-5ee8-b355-16fa08e9ee20
-- title:
--   Explicit Affine Relative Collar Assignment Compose: combined Global Vector left
-- statement:
--   The Explicit Affine Relative Collar Assignment Compose construction uses the combined Global Vector left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentCompose.lean#L178-L186
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentCompose.lean#L178-L186

import Definitions.hex_31.hex_c1.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarCompose
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ Nmid N₁ M₀ M₁ L₀ L₁ : Nat}
variable {hp : Nat.Prime p}
variable
    (C : RelativeAffineCellSystem hp N₀ Nmid M₀ L₀)
    (D : RelativeAffineCellSystem hp Nmid N₁ M₁ L₁)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.combinedGlobalVector_left
    (VC : GlobalVertex hp C → Fin p → Real)
    (VD : GlobalVertex hp D → Fin p → Real)
    (hseam : SeamCompatible C D VC VD)
    (s : CoverVertexSlot hp C) :
    combinedGlobalVector C D VC VD hseam
        (Quotient.mk _ (leftCoverVertex C D s)) =
      VC (Quotient.mk _ s) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.combinedGlobalVector_left
