-- Prove2me | Theorems.hex_ce.hex_44.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackDescent_canonicalAssignment_avoidsOrigin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.canonicalAssignment_avoidsOrigin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:47:11.417377+00:00
-- url     : https://prove2.me/theorems/ce448d86-1181-5659-b32d-de01e198fc08
-- title:
--   Endpoint Stack Affine Pullback Descent: canonical Assignment avoids Origin
-- statement:
--   Every cell of the canonical one-step assignment avoids the origin.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackDescent.lean#L284-L291
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackDescent.lean#L284-L291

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.canonicalAssignment_avoidsOrigin
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (q : (Cells hp A.level).Cell) :
    AvoidsOrigin
      (localVertexMap hp (Cells hp A.level) (canonicalAssignment hp A) q) := by sorry
