-- Prove2me | Theorems.hex_a5.hex_0c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_refined_side_eq_spatialSideWeight_succ
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.refined_side_eq_spatialSideWeight_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:55.569785+00:00
-- url     : https://prove2.me/theorems/a50c8189-9352-55e3-83ab-1e57a5542f18
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: refined side eq spatial Side Weight succ
-- statement:
--   Successor-dimensional form of the refined side bridge, with transports normalized.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1982-L1996
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1982-L1996

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.topOrbitMemberFintype
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbitFaceWitnessFintype

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.refined_side_eq_spatialSideWeight_succ
    (hp : Nat.Prime (n + 1 + 1)) (N L : Nat) (a : Assignment hp N L)
    (orbit : PrimeOrbitCycle.TopOrbit hp)
    (spatial : RefinementWord (n + 1 + 1) N)
    (eta : Fin L → Equiv.Perm (Fin (n + 1 + 1)))
    (r : Fin (n + 1 + 1)) (h : Fin (n + 1)) :
    nonhorizontalMapWeight hp N L a (fun x =>
      sidePrismMap (n + 1) (RefinedAffineMap.chart hp N (orbit, spatial)) r h
        (affineCompMap (n + 1) L eta x)) =
      spatialSideWeight hp N L a eta h
        (iteratedFacetMap n N
          (ReferenceAffineOrbitCount.topRepr hp orbit).realizationContinuousMap
          spatial r) := by sorry
