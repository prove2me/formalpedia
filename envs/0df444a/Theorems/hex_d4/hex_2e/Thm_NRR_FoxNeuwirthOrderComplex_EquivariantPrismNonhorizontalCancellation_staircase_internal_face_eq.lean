-- Prove2me | Theorems.hex_d4.hex_2e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_staircase_internal_face_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.staircase_internal_face_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:49:06.671328+00:00
-- url     : https://prove2.me/theorems/d42e00a6-503a-5cc0-8de1-9a24f79fa861
-- title:
--   Equivariant Prism Nonhorizontal Cancellation: staircase internal face eq
-- statement:
--   Pairing of the two internal facets between adjacent staircase simplices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L668-L677
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismNonhorizontalCancellation.lean#L668-L677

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.staircase_internal_face_eq
    {X : Type} (n : Nat) (sigma : Delta n -> X) (h : Fin n) :
    (fun x => staircasePrismMap n sigma h.castSucc
      (cofacePoint n (Fin.succ h).castSucc x)) =
    (fun x => staircasePrismMap n sigma (Fin.succ h)
      (cofacePoint n (Fin.succ h).castSucc x)) := by sorry
