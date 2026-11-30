-- Prove2me | Theorems.hex_a9.hex_44.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackCore_affine_pullbackEndpointValue_eq_value
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore.affine_pullbackEndpointValue_eq_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:15:46.290139+00:00
-- url     : https://prove2.me/theorems/a94403f6-49f6-54fb-a835-c749986b2c51
-- title:
--   Endpoint Stack Affine Pullback Core: affine pullback Endpoint Value eq value
-- statement:
--   Endpoint specialization: the local affine interpolation is exactly the stored endpoint PL
--   value at the spatial point of the one-step cylinder cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackCore.lean#L94-L123
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackCore.lean#L94-L123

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackCore.affine_pullbackEndpointValue_eq_value
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (q : TopCell hp A.level)
    (r : RelativeSubdivisionCylinderCombinatorics.Cell (p - 1))
    (w : Delta p) :
    (fun c => ∑ i : Fin (p + 1), w i *
        pullbackVertexValue (p - 1) r
          (fun j => A.map (RefinedAffineMap.vertex hp A.level q
            (parentIndex (p := p) hp j)))
          (cylinderIndex (p := p) hp i) c) =
      RefinedAffineMap.value hp A.level A.map q
        (StandardSimplex.ofDelta (RelativeSubdivisionCylinderCombinatorics.spatialPoint (p - 1) r
          (RelativeSubdivisionOneStepCells.localWeight hp w))) := by sorry
