-- Prove2me | Theorems.hex_b3.hex_e5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableEndpointBridges_bridgedMap_refinedVertex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableEndpointBridges.bridgedMap_refinedVertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:34.714204+00:00
-- url     : https://prove2.me/theorems/b3e59290-0b5a-5b63-ac51-9b8800967fad
-- title:
--   Stable Endpoint Bridges: bridged Map refined Vertex
-- statement:
--   In particular, every canonical refined vertex is fixed to the stored endpoint sample.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableEndpointBridges.lean#L534-L544
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableEndpointBridges.lean#L534-L544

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableEndpointBridges.bridgedMap_refinedVertex
    (hp : Nat.Prime p) (F : ZeroFreeMap hp)
    (A : StableRegularApproximation hp F.map)
    (q : TopCell hp A.toRegularApproximation.level) (i : Fin (p - 1 + 1)) :
    (bridgedMap hp F A).map
      (vertex hp A.toRegularApproximation.level q i) =
      A.toRegularApproximation.map
        (vertex hp A.toRegularApproximation.level q i) := by sorry
