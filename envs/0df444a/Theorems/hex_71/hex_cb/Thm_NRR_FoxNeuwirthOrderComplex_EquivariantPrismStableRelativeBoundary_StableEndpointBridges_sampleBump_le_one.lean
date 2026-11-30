-- Prove2me | Theorems.hex_71.hex_cb.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableEndpointBridges_sampleBump_le_one
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableEndpointBridges.sampleBump_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:25.208305+00:00
-- url     : https://prove2.me/theorems/71cb57e7-ea09-5fee-8e27-6667a8242a79
-- title:
--   Stable Endpoint Bridges: sample Bump le one
-- statement:
--   The Stable Endpoint Bridges construction uses the sample Bump le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableEndpointBridges.lean#L255-L267
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableEndpointBridges.lean#L255-L267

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableEndpointBridges.sampleBump_le_one
    (hp : Nat.Prime p) (F : ZeroFreeMap hp)
    (A : StableRegularApproximation hp F.map)
    (z : SampleIndex hp A.toRegularApproximation.level)
    (x : Realization p) :
    sampleBump hp F A z x ≤ 1 := by sorry
