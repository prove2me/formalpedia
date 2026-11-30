-- Prove2me | Theorems.hex_ca.hex_e3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_eval_facetDeterminantPolynomial
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_facetDeterminantPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:00.843131+00:00
-- url     : https://prove2.me/theorems/cae392ac-a915-559e-bd98-86f80fe530af
-- title:
--   Equivariant Prism Genericity Polynomials: eval facet Determinant Polynomial
-- statement:
--   The facet determinant polynomial evaluates to the actual local facet determinant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L163-L173
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L163-L173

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_facetDeterminantPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L) (k : Fin (p + 1)) :
    MvPolynomial.eval a (facetDeterminantPolynomial hp N L q k) =
      AffinePositiveRayBoundary.VertexMap.facetDeterminant hp
        (localVertexMap hp N L a q) k := by sorry
