-- Prove2me | Theorems.hex_a4.hex_d0.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_genericityPolynomial_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.genericityPolynomial_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:12.935045+00:00
-- url     : https://prove2.me/theorems/a4d0cd19-ed0d-540b-baf4-e056014b2c1e
-- title:
--   Equivariant Prism Genericity Polynomials: genericity Polynomial ne zero
-- statement:
--   Public nontriviality theorem for the combined finite genericity family.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L746-L750
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L746-L750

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.genericityPolynomial_ne_zero
    (hp : Nat.Prime p) (N L : Nat) :
    ∀ i : GenericityIndex hp N L,
      genericityPolynomial hp N L i ≠ 0 := by sorry
