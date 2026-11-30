-- Prove2me | Theorems.hex_ce.hex_5f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_codimTwoDeviationMatrix_witness
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.codimTwoDeviationMatrix_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:07.546395+00:00
-- url     : https://prove2.me/theorems/ce5f5f2a-b583-5ec0-9416-54f7e1ccf775
-- title:
--   Equivariant Prism Genericity Nonzero: codim Two Deviation Matrix witness
-- statement:
--   The codimension-two witness evaluates to the identity deviation matrix.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L690-L703
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L690-L703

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.codimTwoDeviationMatrix_witness
    (hp : Nat.Prime p) (N L : Nat)
    (q : PrismCell hp N L) (f : CodimTwoFace p) :
    codimTwoDeviationMatrix hp N L
      (localRealizingAssignment hp N L q (codimTwoWitnessTarget hp f)) q f = 1 := by sorry
