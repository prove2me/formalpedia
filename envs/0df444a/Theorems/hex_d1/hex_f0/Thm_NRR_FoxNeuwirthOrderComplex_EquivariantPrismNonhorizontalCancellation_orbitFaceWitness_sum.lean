-- Prove2me | Theorems.hex_d1.hex_f0.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_orbitFaceWitness_sum
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbitFaceWitness_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:35.840154+00:00
-- url     : https://prove2.me/theorems/d1f0cd57-99c1-5793-99d5-8f19f6847cfa
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: orbit Face Witness sum
-- statement:
--   Expand orbit incidence as a sum over its nonzero face witnesses.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1727-L1772
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L1727-L1772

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbitFaceWitness_sum
    (hp : Nat.Prime p) (c : PrimeOrbitCycle.TopOrbit hp)
    (W : Simplex p (p - 2) -> ZMod p) :
    (∑ qf : PrimeOrbitCycle.FacetOrbit hp,
      ∑ s : c.orbit, ∑ k : Fin p,
        if (((s : c.orbit) : (PrimeOrbitCycle.coveringCycle hp).TopCell).restrict
              (FaceMap.delete (orbitFacetIndex hp k)) =
            PrimeOrbitCycle.facetRepresentative hp qf) then
          SimplicialChain.faceSign (R := ZMod p) (d := p - 2)
              (orbitFacetIndex hp k) * W (PrimeOrbitCycle.facetRepresentative hp qf)
        else 0) =
      ∑ z : OrbitFaceWitness hp c,
        SimplicialChain.faceSign (R := ZMod p) (d := p - 2)
            (orbitFacetIndex hp z.1.2) *
          W (PrimeOrbitCycle.facetRepresentative hp z.1.1.1) := by sorry
