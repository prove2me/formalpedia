-- Prove2me | Theorems.hex_7c.hex_39.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackAffinePullbackDescent_assignment_avoidsOrigin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.assignment_avoidsOrigin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:33.308151+00:00
-- url     : https://prove2.me/theorems/7c3914b1-36e5-5008-93b4-b01abbc83edd
-- title:
--   Endpoint Stack Affine Pullback Descent: assignment avoids Origin
-- statement:
--   Every one-step affine-pullback cell of the descended assignment avoids the origin.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackDescent.lean#L250-L267
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackAffinePullbackDescent.lean#L250-L267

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackAffinePullbackDescent.assignment_avoidsOrigin
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (hcompat : OneStepAffinePullbackCompatible hp A)
    (q : (Cells hp A.level).Cell) :
    AvoidsOrigin
      (localVertexMap hp (Cells hp A.level) (assignment hp A hcompat) q) := by sorry
