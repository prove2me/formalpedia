-- Prove2me | Theorems.hex_9b.hex_f2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollarAssignmentReverse_reverseGlobalVector_mk
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse.reverseGlobalVector_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:45:28.870549+00:00
-- url     : https://prove2.me/theorems/9bf2fba3-92c6-5620-89da-0c59930adb4e
-- title:
--   Explicit Affine Relative Collar Assignment Reverse: reverse Global Vector mk
-- statement:
--   The Explicit Affine Relative Collar Assignment Reverse construction uses the reverse Global Vector mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentReverse.lean#L80-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentReverse.lean#L80-L86

import Definitions.hex_01.hex_b4.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentCompose
import Definitions.hex_23.hex_d6.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarReverse
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentCompose
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ N₁ M L : Nat}
variable {hp : Nat.Prime p}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse.reverseGlobalVector_mk
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C)
    (s : CoverVertexSlot hp (reverseCells C)) :
    reverseGlobalVector C a (Quotient.mk _ s) =
      vectorValue hp C a (Quotient.mk _ (originalCoverVertex C s)) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse.reverseGlobalVector_mk
