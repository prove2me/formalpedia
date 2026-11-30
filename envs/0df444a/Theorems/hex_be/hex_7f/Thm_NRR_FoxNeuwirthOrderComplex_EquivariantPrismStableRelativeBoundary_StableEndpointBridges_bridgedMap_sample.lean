-- Prove2me | Theorems.hex_be.hex_7f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableEndpointBridges_bridgedMap_sample
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableEndpointBridges.bridgedMap_sample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:44.863786+00:00
-- url     : https://prove2.me/theorems/be7f8d47-1b55-5f3f-b856-4240a0f3aa91
-- title:
--   Stable Endpoint Bridges: bridged Map sample
-- statement:
--   The bridged map has exactly the stored approximation value at every translated refined vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableEndpointBridges.lean#L523-L531
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableEndpointBridges.lean#L523-L531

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableEndpointBridges.bridgedMap_sample
    (hp : Nat.Prime p) (F : ZeroFreeMap hp)
    (A : StableRegularApproximation hp F.map)
    (z : SampleIndex hp A.toRegularApproximation.level) :
    (bridgedMap hp F A).map
      (samplePoint hp A.toRegularApproximation.level z) =
      A.toRegularApproximation.map
        (samplePoint hp A.toRegularApproximation.level z) := by sorry
