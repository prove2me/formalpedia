-- Prove2me | Theorems.hex_c7.hex_0e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepEndpoints_coefficient_snoc
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.coefficient_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:15:53.527164+00:00
-- url     : https://prove2.me/theorems/c70e818f-ea70-57ae-8b94-d0ecc424c55b
-- title:
--   Relative Subdivision One Step Endpoints: coefficient snoc
-- statement:
--   Refined Fox--Neuwirth coefficients factor under one final subdivision step.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L101-L108
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepEndpoints.lean#L101-L108

import Definitions.hex_7e.hex_95.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepCells
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EndpointFaceRefinement
open RefinedAffineMap
open EquivariantPrismVertexParameters
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepEndpoints.coefficient_snoc
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp N)
    (pi : Equiv.Perm (Fin p)) :
    RefinedAffineMap.coefficient hp (N + 1) (q.1, Fin.snoc q.2 pi) =
      RefinedAffineMap.coefficient hp N q *
        ((Equiv.Perm.sign pi : Int) : ZMod p) := by sorry
