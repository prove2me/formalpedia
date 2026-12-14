-- Prove2me | Theorems.hex_77.hex_f5.Thm_FourCubes_Minimum_rational_pole_has_integral_residues
-- name    : FourCubes.Minimum.rational_pole_has_integral_residues
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:04:49.025471+00:00
-- url     : https://prove2.me/theorems/77f56b80-6419-55e0-96dd-9f6c6e40a702
-- title:
--   rational pole has integral residues
-- statement:
--   Let integral polynomials H_j have no common prime polynomial divisor over Q, and let a rational function x be outside the rational polynomial ring. It has an integral numerator A and nonzero denominator B such that for every nonzero integer m there is a prime p avoiding m and an integral point r with B(r)=0 modulo p while A(r) and some H_j(r) are nonzero modulo p.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumPoleResidue.lean#L223-L270

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Theorems.hex_6d.hex_82.Thm_FourCubes_Minimum_exists_algebraic_pole_witness
import Theorems.hex_19.hex_53.Thm_FourCubes_Minimum_fraction_nonpolynomial_has_pole
import Theorems.hex_e8.hex_ba.Thm_FourCubes_Minimum_integral_pole_residue_of_algebraic_extension
import Theorems.hex_27.hex_9e.Thm_FourCubes_Minimum_mvPolynomial_clear_denominator

set_option autoImplicit false

namespace FourCubes.Minimum

open Polynomial



















/-- A rational inverse coordinate with a genuine pole has an integral
numerator and denominator whose quotient is excluded by congruences at
arbitrarily fresh primes. The same residue preserves a test coordinate. -/
theorem rational_pole_has_integral_residues {σ ι : Type*} [Fintype σ]
    (H : ι → MvPolynomial σ ℤ)
    (hH : ∀ p : MvPolynomial σ ℚ, Prime p → ∃ j, ¬ p ∣ MvPolynomial.map (algebraMap ℤ ℚ) (H j))
    (x : FractionRing (MvPolynomial σ ℚ))
    (hx : x ∉ Set.range (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))) :
    ∃ A B : MvPolynomial σ ℤ, B ≠ 0 ∧
      algebraMap _ _ (MvPolynomial.map (algebraMap ℤ ℚ) A) /
        algebraMap _ _ (MvPolynomial.map (algebraMap ℤ ℚ) B) = x ∧
      ∀ m : ℤ, m ≠ 0 → ∃ (p : ℕ) (r : σ → ℤ) (j : ι),
        p.Prime ∧ ¬ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ B.eval r ∧
          ¬ (p : ℤ) ∣ A.eval r ∧ ¬ (p : ℤ) ∣ (H j).eval r := by sorry



end FourCubes.Minimum
