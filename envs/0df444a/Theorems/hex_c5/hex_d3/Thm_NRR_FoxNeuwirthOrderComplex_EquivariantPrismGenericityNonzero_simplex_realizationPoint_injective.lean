-- Prove2me | Theorems.hex_c5.hex_d3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_simplex_realizationPoint_injective
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.simplex_realizationPoint_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:34.041348+00:00
-- url     : https://prove2.me/theorems/c5d3c7e0-7004-5590-8731-1a85e55ef696
-- title:
--   Equivariant Prism Genericity Nonzero: simplex realization Point injective
-- statement:
--   The affine realization chart of a strict order-complex simplex is injective.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L94-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L94-L102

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.simplex_realizationPoint_injective
    {d : Nat} (s : Simplex p d) :
    Function.Injective s.realizationPoint := by sorry
