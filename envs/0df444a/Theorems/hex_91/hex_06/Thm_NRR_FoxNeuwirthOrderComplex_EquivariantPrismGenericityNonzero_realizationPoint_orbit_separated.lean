-- Prove2me | Theorems.hex_91.hex_06.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_realizationPoint_orbit_separated
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.realizationPoint_orbit_separated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:28.963471+00:00
-- url     : https://prove2.me/theorems/9106a182-2b6a-5c52-90b5-9c6eae438476
-- title:
--   Equivariant Prism Genericity Nonzero: realization Point orbit separated
-- statement:
--   A prime translate of a point in one strict simplex can lie in that same simplex only for the
--   identity group element.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L377-L420
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L377-L420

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.realizationPoint_orbit_separated
    (hp : Nat.Prime p) {d : Nat} (s : Simplex p d)
    (w v : StandardSimplex d) (g : PrimeSymmetry hp)
    (h : g • s.realizationPoint w = s.realizationPoint v) :
    g = 1 := by sorry
