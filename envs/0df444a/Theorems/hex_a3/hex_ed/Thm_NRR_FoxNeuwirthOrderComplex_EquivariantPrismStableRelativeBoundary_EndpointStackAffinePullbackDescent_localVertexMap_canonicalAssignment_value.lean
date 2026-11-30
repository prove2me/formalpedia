-- Prove2me | Theorems.hex_a3.hex_ed.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackDescent_localVertexMap_canonicalAssignment_value
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.localVertexMap_canonicalAssignment_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:44.718436+00:00
-- url     : https://prove2.me/theorems/a3ed34d7-c637-52c8-8db7-07411564fcd6
-- title:
--   Endpoint Stack Affine Pullback Descent: local Vertex Map canonical Assignment value
-- statement:
--   Local values of the canonical assignment use the affine-pullback formula.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackDescent.lean#L270-L281
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackDescent.lean#L270-L281

import Definitions.hex_23.hex_4d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackCore
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_bd.hex_0d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackAffinePullbackDescent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open EquivariantPrismVertexParameters
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.localVertexMap_canonicalAssignment_value
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (q : (Cells hp A.level).Cell)
    (i : Fin (p + 1)) :
    (localVertexMap hp (Cells hp A.level) (canonicalAssignment hp A) q).value i =
      EndpointStackAffinePullbackCore.pullbackVertexValue (p - 1) q.2
        (fun j => A.map (RefinedAffineMap.vertex hp A.level q.1
          (parentIndex (p := p) hp j))) (cylinderIndex hp i) := by sorry
