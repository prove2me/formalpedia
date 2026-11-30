-- Prove2me | Theorems.hex_4a.hex_3a.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_eval_codimTwoMinorPolynomial
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_codimTwoMinorPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:29.250166+00:00
-- url     : https://prove2.me/theorems/4a3a7d5f-c7b7-5306-bee3-2c2100112779
-- title:
--   Equivariant Prism Genericity Polynomials: eval codim Two Minor Polynomial
-- statement:
--   The codimension-two minor polynomial evaluates to the corresponding real determinant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L234-L242
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L234-L242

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_codimTwoMinorPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L) (f : CodimTwoFace p) :
    MvPolynomial.eval a (codimTwoMinorPolynomial hp N L q f) =
      Matrix.det (codimTwoDeviationMatrix hp N L a q f) := by sorry
