-- Prove2me | Theorems.hex_9b.hex_ca.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackCore_pullbackVertexValue_upper
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore.pullbackVertexValue_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:19:01.869567+00:00
-- url     : https://prove2.me/theorems/9bca771c-3be2-42ae-a0e5-67094029f947
-- title:
--   Endpoint Stack Affine Pullback Core: pullback Vertex Value upper
-- statement:
--   On an upper barycentric facet, affine pullback gives the parent affine value at the
--   corresponding prefix barycenter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackCore.lean#L83-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackCore.lean#L83-L90

import Definitions.hex_9f.hex_c9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepEndpoints
import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Definitions.hex_23.hex_4d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackCore
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p d n : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore.pullbackVertexValue_upper
    (d : Nat) (pi : Equiv.Perm (Fin (d + 1)))
    (V : Fin (d + 1) → Fin n → Real) (i : Fin (d + 1)) :
    pullbackVertexValue d (RelativeSubdivisionCylinderCombinatorics.upperCell d pi) V i.succ =
      fun c => ∑ j : Fin (d + 1), prefixBarycenter d pi i j * V j c := by sorry
