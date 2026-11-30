-- Prove2me | Theorems.hex_a5.hex_ac.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_facetMatrix_witness
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.facetMatrix_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:01.908894+00:00
-- url     : https://prove2.me/theorems/a5acf472-80ff-5112-b379-f35582867f99
-- title:
--   Equivariant Prism Genericity Nonzero: facet Matrix witness
-- statement:
--   The real facet matrix produced by the witness assignment is triangular with diagonal one.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L583-L608
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L583-L608

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
open ReferenceAffineOrbitCount
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.facetMatrix_witness
    (hp : Nat.Prime p) (N L : Nat)
    (q : PrismCell hp N L) (k : Fin (p + 1)) :
    AffinePositiveRayBoundary.VertexMap.facetMatrix hp
      (localVertexMap hp N L
        (localRealizingAssignment hp N L q (facetWitnessTarget hp k)) q) k =
      fun r c => Fin.lastCases (1 : Real)
        (fun s => Fin.lastCases 0 (fun t => if s = t then 1 else 0)
          (AffinePositiveRayBoundary.VertexMap.augmentedRowEquiv hp c))
        (AffinePositiveRayBoundary.VertexMap.augmentedRowEquiv hp r) := by sorry
