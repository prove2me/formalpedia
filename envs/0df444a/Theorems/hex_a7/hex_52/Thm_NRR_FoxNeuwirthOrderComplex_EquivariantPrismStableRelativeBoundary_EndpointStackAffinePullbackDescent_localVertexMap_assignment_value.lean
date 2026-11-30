-- Prove2me | Theorems.hex_a7.hex_52.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackDescent_localVertexMap_assignment_value
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.localVertexMap_assignment_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:31.000179+00:00
-- url     : https://prove2.me/theorems/a752aeea-2bc0-576e-9eec-11463622d199
-- title:
--   Endpoint Stack Affine Pullback Descent: local Vertex Map assignment value
-- statement:
--   Local vertex values of the descended assignment are exactly the simplex-local affine pullback.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackDescent.lean#L236-L247
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackDescent.lean#L236-L247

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.localVertexMap_assignment_value
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (hcompat : OneStepAffinePullbackCompatible hp A)
    (q : (Cells hp A.level).Cell)
    (i : Fin (p + 1)) :
    (localVertexMap hp (Cells hp A.level) (assignment hp A hcompat) q).value i =
      EndpointStackAffinePullbackCore.pullbackVertexValue (p - 1) q.2
        (fun j => A.map (RefinedAffineMap.vertex hp A.level q.1
          (parentIndex (p := p) hp j))) (cylinderIndex hp i) := by sorry
