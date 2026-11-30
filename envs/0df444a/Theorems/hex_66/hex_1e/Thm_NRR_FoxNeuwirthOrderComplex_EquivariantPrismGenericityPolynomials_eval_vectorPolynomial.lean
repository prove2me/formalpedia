-- Prove2me | Theorems.hex_66.hex_1e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_eval_vectorPolynomial
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_vectorPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:00.635651+00:00
-- url     : https://prove2.me/theorems/661eba3d-27bb-5c65-bc24-07427ff3c501
-- title:
--   Equivariant Prism Genericity Polynomials: eval vector Polynomial
-- statement:
--   The Equivariant Prism Genericity Polynomials construction uses the eval vector Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L97-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L97-L102

import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
set_option autoImplicit true
open NRR
open scoped BigOperators
open MvPolynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials
open EquivariantPrismVertexParameters
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_vectorPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (x : GlobalVertex hp N L) (j : Fin p) :
    MvPolynomial.eval a (vectorPolynomial hp N L x j) =
      vectorValue hp N L a x j := by sorry
