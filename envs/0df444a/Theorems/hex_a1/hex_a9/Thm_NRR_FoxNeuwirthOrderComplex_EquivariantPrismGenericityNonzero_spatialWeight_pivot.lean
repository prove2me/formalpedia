-- Prove2me | Theorems.hex_a1.hex_a9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_spatialWeight_pivot
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.spatialWeight_pivot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:35.901193+00:00
-- url     : https://prove2.me/theorems/a1a969a3-8a70-536c-bf1f-3ec9d7604702
-- title:
--   Equivariant Prism Genericity Nonzero: spatial Weight pivot
-- statement:
--   The doubled spatial coordinate is the sum of the two staircase coordinates.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L192-L228
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L192-L228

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.spatialWeight_pivot
    (hp : Nat.Prime p) (k : Fin p) (w : StandardSimplex p) :
    spatialWeight hp k w (spatialIndex hp k) =
      w k.castSucc + w ⟨k.1 + 1, by have := k.2; omega⟩ := by sorry
