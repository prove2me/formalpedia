-- Prove2me | Theorems.hex_7d.hex_d8.Thm_POLY_hilbert_prime_avoiding_int_poly
-- name    : POLY.hilbert_prime_avoiding_int_poly
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:09:40.838754+00:00
-- url     : https://prove2.me/theorems/7dd8b091-cc9a-51e4-b500-12be7a1d3a6b
-- title:
--   Hilbert prime avoidance with a specified nonzero polynomial
-- statement:
--   Assume the density inputs for Q. For a monic irreducible polynomial Q over the rational polynomial ring in n parameters of univariate degree greater than one, any nonzero integral polynomial G and nonzero modulus N, there is a prime p not dividing N and a residue vector a such that G(a) is nonzero modulo p and every integer specialization congruent to a makes Q root-free over Q.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/PrimitiveResidue.lean#L16-L94

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge
import Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Definitions.hex_e4.hex_8e.Def_FourCubesMinimum_POLY_Irreducibility_HilbertIntegral
import Definitions.hex_82.hex_a6.Def_FourCubesMinimum_POLY_Irreducibility_HilbertKronecker
import Definitions.hex_ee.hex_b1.Def_FourCubesMinimum_POLY_Irreducibility_Hilbert
import Theorems.hex_7c.hex_b0.Thm_POLY_MvPolynomial_WeakHilbertProperty_holdsOnSubprogressions_eval_ne_zero
import Theorems.hex_64.hex_65.Thm_POLY_MvPolynomial_WeakHilbertProperty_holdsOnSubprogressions_irreducible_map_eval
import Theorems.hex_a3.hex_81.Thm_POLY_MvPolynomial_WeakHilbertProperty_succ
import Theorems.hex_55.hex_1d.Thm_POLY_MvPolynomial_exists_scaleRoots_mem_lifts
import Theorems.hex_e7.hex_e0.Thm_POLY_MvPolynomial_weakHilbertProperty_zero
import Theorems.hex_78.hex_b6.Thm_POLY_Polynomial_exists_irreducible_map_evalRingHom
import Theorems.hex_80.hex_07.Thm_POLY_Polynomial_exists_notMem_forall_eval_notMem

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Original author: Bastiaan J Braams.
Adapted from POLY.Irreducibility.Hilbert to preserve a specified nonzero residue.
-/

open MvPolynomial
open scoped NumberField

namespace POLY

/-- The Hilbert residue class can also satisfy a specified integral
polynomial nonvanishing condition modulo the fresh prime. -/
theorem hilbert_prime_avoiding_int_poly [NumberField.Chebotarev.DensityInputs ℚ] {n : ℕ}
    (Q : Polynomial (MvPolynomial (Fin n) ℚ)) (hQ : Q.Monic)
    (hirr : Irreducible Q) (hdeg : 1 < Q.natDegree)
    (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) (N : ℕ) (hN : N ≠ 0) :
    ∃ (p : ℕ) (a : Fin n → ℤ), p.Prime ∧ ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ G.eval a ∧
      ∀ (s : Fin n → ℤ), (∀ i, s i ≡ a i [ZMOD (p : ℤ)]) →
        ∀ z : ℚ, (Q.map (eval (fun i => (s i : ℚ)))).eval z ≠ 0 := by sorry

end POLY
