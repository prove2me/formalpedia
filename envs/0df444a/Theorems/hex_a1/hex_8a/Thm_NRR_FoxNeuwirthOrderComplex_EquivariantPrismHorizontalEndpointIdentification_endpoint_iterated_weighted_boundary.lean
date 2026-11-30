-- Prove2me | Theorems.hex_a1.hex_8a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismHorizontalEndpointIdentification_endpoint_iterated_weighted_boundary
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.endpoint_iterated_weighted_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:42.066559+00:00
-- url     : https://prove2.me/theorems/a18a999b-5207-5f2e-920c-ab10b8af3e79
-- title:
--   Equivariant Prism Horizontal Endpoint Identification: endpoint iterated weighted boundary
-- statement:
--   Endpoint-index form of the iterated weighted-boundary theorem. This packages the single
--   `Fin p` versus `Fin (p - 1 + 1)` transport used by every horizontal endpoint calculation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L89-L109
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismHorizontalEndpointIdentification.lean#L89-L109

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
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
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
open AffinePositiveRayBoundary
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.endpoint_iterated_weighted_boundary
    {X : Type} (hp : Nat.Prime p) (L : Nat)
    (sigma : Delta p → X)
    (W : (Delta (p - 1) → X) → ZMod p) :
    (∑ rho : Fin L → Equiv.Perm (Fin (p + 1)),
      iteratedSign (ZMod p) L rho *
        ∑ k : Fin (p + 1),
          endpointFaceSign hp k *
            W (endpointIteratedFacetMap hp L sigma rho k)) =
      ∑ j : Fin (p + 1),
        endpointFaceSign hp j *
          ∑ eta : RefinementWord p L,
            subdivisionSign L eta *
              W (endpointIteratedBoundaryMap hp L sigma j eta) := by sorry
