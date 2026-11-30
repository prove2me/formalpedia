-- Prove2me | Theorems.hex_85.hex_bc.Thm_CurveSymmetry_quad_derivative_ne_zero
-- name    : CurveSymmetry.quad_derivative_ne_zero
-- status  : Proved
-- author  : @carlok
-- created : 2026-10-07T12:43:48.693263+00:00
-- url     : https://prove2.me/theorems/85bcebd1-77e2-4439-8c6f-a1045b56d49d
-- title:
--   The derivative $h'(t)$ is nonzero in the function field of $w^2=h(t)$ when $h$ has a root
-- statement:
--   Let $h\in\mathbb C[t]$ be a squarefree polynomial such that $W^2-h$ is irreducible in $\mathbb C(t)[W]$, and let $K=\mathbb C(t)[W]/(W^2-h)$ be the function field of the double cover $w^2=h(t)$, where $t$ and $w$ denote the classes of $t$ and $W$. Let $h'$ be the derivative of $h$ and $h'(t)$ its image in $K$.
--
--   Let $c\in\mathbb C$ with $h(c)=0$. Then
--   $$h'(t)\ne0\quad\text{in }K.$$
--
--   It allows division by $h'(t)$ in the regularity criteria at the points over the roots of $h$ and, applied to the conjugate cover (whose polynomial vanishes at $0$), at the place over $t=\infty$ of the family; in this way it enters the formal proof of the genus clause of Lemma 4 of the note (the normalization of $V_\alpha$ has genus $m$) and, through the case $m=2$, of Remark 5.
--
--   **Formalization Note**: the hypotheses that $h$ is squarefree and that $W^2-h$ is irreducible are `Fact` instances; the root $c$ enters only through the hypothesis $h(c)=0$.
-- source:
--   C. Perassi, Sharp symmetry bounds for real algebraic curves (note): lemma of the formalization, for Lemma 4, pp. 3-4, https://github.com/carlok/curve-symmetry-lean/blob/d99bc17a1c397956c05d7417de50f9beed56580f/sharp_symmetry_bounds.pdf. Lean: https://github.com/carlok/curve-symmetry-lean/blob/d99bc17a1c397956c05d7417de50f9beed56580f/lean/HolomorphicDifferentials.lean (C. Perassi)

import Definitions.hex_15.hex_a4.Def_CurveSymmetry_01_RealLoci
import Definitions.hex_26.hex_e6.Def_CurveSymmetry_02_FamilyBasics
import Definitions.hex_2c.hex_10.Def_CurveSymmetry_03_IsometriesAndCharts
import Definitions.hex_47.hex_7a.Def_CurveSymmetry_05_FamilyFunctionField
import Definitions.hex_bf.hex_43.Def_CurveSymmetry_06_QuadraticRing
import Definitions.hex_3f.hex_e7.Def_CurveSymmetry_07_Places
import Definitions.hex_22.hex_1a.Def_CurveSymmetry_08_Differentials
import Definitions.hex_c9.hex_7a.Def_CurveSymmetry_09_Genus
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

open CurveSymmetry
set_option autoImplicit false
open Polynomial
variable (h : ℂ[X]) [Fact (Squarefree h)] [Fact (Irreducible (quadRat h))]
  (c d : ℂ) (hd : d ^ 2 = h.eval c)

theorem CurveSymmetry.quad_derivative_ne_zero (hc : h.eval c = 0) :
    algebraMap ℂ[X] (QuadField h) h.derivative ≠ 0 := by sorry
