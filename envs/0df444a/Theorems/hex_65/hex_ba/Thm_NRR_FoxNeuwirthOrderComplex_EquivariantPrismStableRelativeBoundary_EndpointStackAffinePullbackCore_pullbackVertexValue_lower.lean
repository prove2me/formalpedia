-- Prove2me | Theorems.hex_65.hex_ba.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackCore_pullbackVertexValue_lower
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore.pullbackVertexValue_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:15:46.151696+00:00
-- url     : https://prove2.me/theorems/65ba33a7-f7b0-531b-8637-780d2e563dc1
-- title:
--   Endpoint Stack Affine Pullback Core: pullback Vertex Value lower
-- statement:
--   The affine-pullback convention fixes every coarse lower-boundary vertex literally.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackCore.lean#L73-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackCore.lean#L73-L79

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore.pullbackVertexValue_lower
    (d : Nat) (V : Fin (d + 1) → Fin n → Real) (i : Fin (d + 1)) :
    pullbackVertexValue d (RelativeSubdivisionCylinderCombinatorics.lowerCell d) V i.succ = V i := by sorry
