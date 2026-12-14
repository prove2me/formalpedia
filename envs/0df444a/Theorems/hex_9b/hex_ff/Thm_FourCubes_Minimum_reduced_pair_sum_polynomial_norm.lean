-- Prove2me | Theorems.hex_9b.hex_ff.Thm_FourCubes_Minimum_reduced_pair_sum_polynomial_norm
-- name    : FourCubes.Minimum.reduced_pair_sum_polynomial_norm
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:59:52.170431+00:00
-- url     : https://prove2.me/theorems/9bffe727-59fc-5f91-b2a6-a5bd12c00cfd
-- title:
--   reduced pair sum polynomial norm
-- statement:
--   For rational polynomial quadruple (x,y,z,w) of zero cube sum with x+y=ga and z+w=−gc, g,a,c nonzero and a,c relatively prime, the Eisenstein coefficient extension of a equals a nonzero rational scalar times R times its coefficientwise conjugate.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumPolynomialNorm.lean#L177-L214

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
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
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Theorems.hex_f9.hex_b1.Thm_FourCubes_Minimum_associated_norm_of_relPrime_fraction

set_option autoImplicit false

namespace FourCubes.Minimum




open MvPolynomial



























/-- The relatively prime reduced pair sum in §5.2 is, up to a nonzero
rational constant, the norm of a polynomial with Eisenstein coefficients. -/
theorem reduced_pair_sum_polynomial_norm {σ : Type*} {x y z w g a c : MvPolynomial σ ℚ}
    (hg : g ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hac : IsRelPrime a c)
    (hcube : x^3+y^3+z^3+w^3 = 0)
    (hleft : x+y = g*a) (hright : z+w = -(g*c)) :
    ∃ k : ℚ, k ≠ 0 ∧ ∃ R : MvPolynomial σ p2m_FourCubes_MinimumPolynomialNorm_K,
      extendRationalCoefficients a = C (algebraMap ℚ p2m_FourCubes_MinimumPolynomialNorm_K k) * (R*eisensteinConjugation σ R) := by sorry




end FourCubes.Minimum
