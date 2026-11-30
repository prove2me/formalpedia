-- Prove2me | Theorems.hex_56.hex_b9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_iterated_weighted_boundary
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.iterated_weighted_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:40:29.982371+00:00
-- url     : https://prove2.me/theorems/56b99387-f4b3-519d-a19c-d25b2ee7db5b
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: iterated weighted boundary
-- statement:
--   Weighted boundary formula for an arbitrary number of barycentric subdivisions.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L386-L487
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L386-L487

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.iterated_weighted_boundary
    {R X : Type} [CommRing R]
    (n N : Nat) (sigma : Delta (n + 1) -> X)
    (W : (Delta n -> X) -> R) :
    (∑ rho : Fin N -> Equiv.Perm (Fin (n + 2)),
      iteratedSign R N rho *
        ∑ k : Fin (n + 2),
          SimplicialChain.faceSign k * W (iteratedFacetMap n N sigma rho k)) =
    ∑ j : Fin (n + 2),
      SimplicialChain.faceSign j *
        ∑ eta : Fin N -> Equiv.Perm (Fin (n + 1)),
          iteratedSign R N eta * W (iteratedBoundaryMap n N sigma j eta) := by sorry
