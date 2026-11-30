-- Prove2me | Theorems.hex_7e.hex_c7.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableEndpointBridges_endpointInterpolant_refinedVertex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableEndpointBridges.endpointInterpolant_refinedVertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:40.594379+00:00
-- url     : https://prove2.me/theorems/7ec791b3-1c96-584a-9428-b8f3f3a56686
-- title:
--   Stable Endpoint Bridges: endpoint Interpolant refined Vertex
-- statement:
--   The endpoint interpolant has exactly the approximation's refined vertex samples.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableEndpointBridges.lean#L594-L602
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableEndpointBridges.lean#L594-L602

import Definitions.hex_22.hex_b2.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivisionExact
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_d3.hex_bc.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableEndpointBridges
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableEndpointBridges
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StableCollarRelativeSubdivisionExact
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableEndpointBridges.endpointInterpolant_refinedVertex
    (hp : Nat.Prime p) (F : ZeroFreeMap hp)
    (A : StableRegularApproximation hp F.map)
    (q : TopCell hp A.toRegularApproximation.level) (i : Fin (p - 1 + 1)) :
    (endpointInterpolant hp F A).map.map
      (vertex hp A.toRegularApproximation.level q i) =
      A.toRegularApproximation.map
        (vertex hp A.toRegularApproximation.level q i) := by sorry
