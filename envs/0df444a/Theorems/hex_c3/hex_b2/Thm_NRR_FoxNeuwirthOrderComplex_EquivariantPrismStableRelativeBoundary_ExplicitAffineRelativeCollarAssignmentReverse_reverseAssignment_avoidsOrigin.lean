-- Prove2me | Theorems.hex_c3.hex_b2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollarAssignmentReverse_reverseAssignment_avoidsOrigin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse.reverseAssignment_avoidsOrigin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:45:28.917749+00:00
-- url     : https://prove2.me/theorems/c3b26bab-d09e-5365-9ec9-8aecfc622907
-- title:
--   Explicit Affine Relative Collar Assignment Reverse: reverse Assignment avoids Origin
-- statement:
--   Cellwise origin avoidance is preserved under reversal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentReverse.lean#L122-L130
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarAssignmentReverse.lean#L122-L130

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollarAssignmentReverse.reverseAssignment_avoidsOrigin
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C)
    (ha : ∀ q : C.Cell, AvoidsOrigin (localVertexMap hp C a q)) :
    ∀ q : (reverseCells C).Cell,
      AvoidsOrigin
        (localVertexMap hp (reverseCells C) (reverseAssignment C a) q) := by sorry
