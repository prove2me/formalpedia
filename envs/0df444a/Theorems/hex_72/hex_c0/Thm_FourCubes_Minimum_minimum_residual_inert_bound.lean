-- Prove2me | Theorems.hex_72.hex_c0.Thm_FourCubes_Minimum_minimum_residual_inert_bound
-- name    : FourCubes.Minimum.minimum_residual_inert_bound
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:04:05.668937+00:00
-- url     : https://prove2.me/theorems/72c0563b-05a0-5af0-a4be-52555274f30a
-- title:
--   minimum residual inert bound
-- statement:
--   For an integral polynomial quadruple v satisfying the cube identity whose rational coordinate polynomials have no nonunit common divisor, there is a bound such that for any larger prime p≡2 mod 3, v(t) cannot equal pq when q has all three left sums and total sum nonzero modulo p and all right sums nonzero.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumContent.lean#L256-L309

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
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
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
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
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
import Theorems.hex_9f.hex_28.Thm_FourCubes_Minimum_inert_eisenstein_norm_residue_zero
import Theorems.hex_dc.hex_da.Thm_FourCubes_Minimum_minimum_rational_pair_norms
import Theorems.hex_27.hex_9e.Thm_FourCubes_Minimum_mvPolynomial_clear_denominator

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial



































/-- Outside a bound determined by the residual polynomial tuple, inert
primes cannot be carried by a hit of that tuple at which the selected sums
of the rescaled target are prime to p. -/
theorem minimum_residual_inert_bound {σ : Type*} (v : Quadruple (MvPolynomial σ ℤ))
    (hcube : v.cubeSum = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ,
      p ∣ map (algebraMap ℤ ℚ) v.x → p ∣ map (algebraMap ℤ ℚ) v.y →
      p ∣ map (algebraMap ℤ ℚ) v.z → p ∣ map (algebraMap ℤ ℚ) v.w → IsUnit p) :
    ∃ bound : ℕ, ∀ p : ℕ, p.Prime → p % 3 = 2 → bound < p →
      ∀ (t : σ → ℤ) (q : Quadruple ℤ),
        (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j) →
        (∀ j, minimumRightPairSum q j ≠ 0) →
        ¬ (p : ℤ) ∣ minimumTotalSum q → v.map (eval t) ≠ q.scale (p : ℤ) := by sorry



end FourCubes.Minimum
