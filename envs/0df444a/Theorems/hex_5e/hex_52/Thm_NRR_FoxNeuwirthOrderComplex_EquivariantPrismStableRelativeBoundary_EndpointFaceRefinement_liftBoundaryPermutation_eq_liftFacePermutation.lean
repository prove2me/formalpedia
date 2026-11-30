-- Prove2me | Theorems.hex_5e.hex_52.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointFaceRefinement_liftBoundaryPermutation_eq_liftFacePermutation
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.liftBoundaryPermutation_eq_liftFacePermutation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:12:47.26882+00:00
-- url     : https://prove2.me/theorems/5e525290-87d6-56ca-8399-f53fd5c4d0ea
-- title:
--   Endpoint Face Refinement: lift Boundary Permutation eq lift Face Permutation
-- statement:
--   The generic lift agrees with the standard last-face decomposition in successor dimensions.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L229-L231
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointFaceRefinement.lean#L229-L231

import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement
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
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.liftBoundaryPermutation_eq_liftFacePermutation
    (n : Nat) (j : Fin (n + 2)) (pi : Equiv.Perm (Fin (n + 1))) :
    liftBoundaryPermutation j pi = liftFacePermutation n j pi := by sorry
