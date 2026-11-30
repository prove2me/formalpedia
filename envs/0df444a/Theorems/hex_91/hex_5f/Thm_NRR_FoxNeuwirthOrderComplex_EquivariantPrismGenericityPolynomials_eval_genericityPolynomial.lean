-- Prove2me | Theorems.hex_91.hex_5f.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_eval_genericityPolynomial
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_genericityPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:25.511084+00:00
-- url     : https://prove2.me/theorems/915f47c8-1cd3-50f5-ab05-7b8fb8889bb7
-- title:
--   Equivariant Prism Genericity Polynomials: eval genericity Polynomial
-- statement:
--   Evaluation of the combined family, split into its two geometric meanings.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L263-L274
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L263-L274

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.eval_genericityPolynomial
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (i : GenericityIndex hp N L) :
    MvPolynomial.eval a (genericityPolynomial hp N L i) =
      match i with
      | Sum.inl qk =>
          AffinePositiveRayBoundary.VertexMap.facetDeterminant hp
            (localVertexMap hp N L a qk.1) qk.2
      | Sum.inr qf => Matrix.det (codimTwoDeviationMatrix hp N L a qf.1 qf.2) := by sorry
