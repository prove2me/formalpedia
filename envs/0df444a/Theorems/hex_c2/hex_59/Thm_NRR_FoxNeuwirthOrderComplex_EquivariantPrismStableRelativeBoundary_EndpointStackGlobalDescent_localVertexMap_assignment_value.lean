-- Prove2me | Theorems.hex_c2.hex_59.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_EndpointStackGlobalDescent_localVertexMap_assignment_value
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent.localVertexMap_assignment_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:05.746269+00:00
-- url     : https://prove2.me/theorems/c25904f7-3518-5eb6-8872-7d7f855f9e6b
-- title:
--   Endpoint Stack Global Descent: local Vertex Map assignment value
-- statement:
--   Local vertex map of the descended assignment is exactly the simplex-local last-vertex map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackGlobalDescent.lean#L202-L212
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EndpointStackGlobalDescent.lean#L202-L212

import Definitions.hex_eb.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackLastVertexCore
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_56.hex_8d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackGlobalDescent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent
noncomputable section
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackGlobalDescent.localVertexMap_assignment_value
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F)
    (hcompat : OneStepLastVertexCompatible hp A)
    (q : (Cells hp A.level).Cell)
    (i : Fin (p + 1)) :
    (Polynomials.localVertexMap hp (Cells hp A.level) (assignment hp A hcompat) q).value i =
      A.map (RefinedAffineMap.vertex hp A.level q.1
        (EndpointStackLastVertexCore.endpointIndex hp q.2 i)) := by sorry
