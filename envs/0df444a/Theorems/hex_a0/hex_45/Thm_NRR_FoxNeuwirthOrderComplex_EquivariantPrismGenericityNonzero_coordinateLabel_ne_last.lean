-- Prove2me | Theorems.hex_a0.hex_45.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_coordinateLabel_ne_last
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.coordinateLabel_ne_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:58.254887+00:00
-- url     : https://prove2.me/theorems/a0451cfe-3c5e-5ef1-819e-a73c28d1bada
-- title:
--   Equivariant Prism Genericity Nonzero: coordinate Label ne last
-- statement:
--   No fixed difference-coordinate label is the omitted label.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L547-L553
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L547-L553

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.coordinateLabel_ne_last
    (hp : Nat.Prime p) (r : Fin (p - 1)) :
    coordinateLabel hp r ≠ lastLabel hp := by sorry
