-- Prove2me | Theorems.hex_6a.hex_3d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollarAssignmentCompose_vectorValue_combinedAssignment_left_sample
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.vectorValue_combinedAssignment_left_sample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:53.940388+00:00
-- url     : https://prove2.me/theorems/6a3deb1d-800a-5cfe-86e5-cdab1a18117b
-- title:
--   Explicit Affine Relative Collar Assignment Compose: vector Value combined Assignment left sample
-- statement:
--   On a left local slot, the combined assignment reconstructs the left component vector.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentCompose.lean#L267-L275
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentCompose.lean#L267-L275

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.vectorValue_combinedAssignment_left_sample
    (a : Assignment hp C)
    (b : Assignment hp D)
    (hseam : SeamCompatible C D (vectorValue hp C a) (vectorValue hp D b))
    (s : C.VertexSlot) :
    vectorValue hp (combinedCells C D) (combinedAssignment C D a b hseam)
        (sampleVertex hp (combinedCells C D) (Sum.inl s.1, s.2)) =
      vectorValue hp C a (sampleVertex hp C s) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentCompose.vectorValue_combinedAssignment_left_sample
