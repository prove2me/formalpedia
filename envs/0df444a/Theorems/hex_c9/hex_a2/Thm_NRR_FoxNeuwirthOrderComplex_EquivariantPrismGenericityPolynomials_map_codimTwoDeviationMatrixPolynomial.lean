-- Prove2me | Theorems.hex_c9.hex_a2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_map_codimTwoDeviationMatrixPolynomial
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.map_codimTwoDeviationMatrixPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:01.852925+00:00
-- url     : https://prove2.me/theorems/c9a2e614-7a6a-5553-9070-764fa30c8a6d
-- title:
--   Equivariant Prism Genericity Polynomials: map codim Two Deviation Matrix Polynomial
-- statement:
--   Evaluation of the polynomial codimension-two matrix gives the corresponding real matrix.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L224-L231
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L224-L231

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.map_codimTwoDeviationMatrixPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L) (f : CodimTwoFace p) :
    (assignmentEvalHom hp N L a).mapMatrix
        (codimTwoDeviationMatrixPolynomial hp N L q f) =
      codimTwoDeviationMatrix hp N L a q f := by sorry
