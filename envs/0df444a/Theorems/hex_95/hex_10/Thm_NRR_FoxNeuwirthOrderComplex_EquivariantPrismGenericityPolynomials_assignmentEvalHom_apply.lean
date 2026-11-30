-- Prove2me | Theorems.hex_95.hex_10.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityPolynomials_assignmentEvalHom_apply
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.assignmentEvalHom_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:57.516229+00:00
-- url     : https://prove2.me/theorems/9510037b-fa94-59dd-b657-0f70cceb45b3
-- title:
--   Equivariant Prism Genericity Polynomials: assignment Eval Hom apply
-- statement:
--   The Equivariant Prism Genericity Polynomials construction uses the assignment Eval Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L85-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityPolynomials.lean#L85-L88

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.assignmentEvalHom_apply
    (hp : Nat.Prime p) (N L : Nat) (a : Assignment hp N L)
    (P : PolynomialRing hp N L) :
    assignmentEvalHom hp N L a P = MvPolynomial.eval a P := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityPolynomials.assignmentEvalHom_apply
