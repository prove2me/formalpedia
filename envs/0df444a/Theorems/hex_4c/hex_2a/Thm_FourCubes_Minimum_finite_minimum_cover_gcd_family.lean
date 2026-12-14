-- Prove2me | Theorems.hex_4c.hex_2a.Thm_FourCubes_Minimum_finite_minimum_cover_gcd_family
-- name    : FourCubes.Minimum.finite_minimum_cover_gcd_family
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:03:37.37052+00:00
-- url     : https://prove2.me/theorems/4c2a3c98-ef95-5ae6-a3f9-4be0b6fc30e7
-- title:
--   finite minimum cover gcd family
-- statement:
--   For a zero-cube-sum polynomial quadruple over the integral Eisenstein ring, with each of the eleven selected pairs not both identically zero, there is a finite family of eleven polynomial coordinates over the fraction field. Whenever an integral source point hits a primitive test quadruple up to sign, one member evaluates to the eleven selected test gcd values.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumCoverGcd.lean#L105-L148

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
import Theorems.hex_75.hex_9f.Thm_FourCubes_Eisenstein_isUnit_coefficients
import Theorems.hex_ed.hex_d5.Thm_FourCubes_Minimum_polynomial_pair_gcd_specializes

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial































/-- For each fixed polynomial four-cube map, a finite family of row
polynomials recovers the eleven evaluated test gcds at every primitive hit.
The row polynomials here use the gcd normalization of the integral ring. -/
theorem finite_minimum_cover_gcd_family {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E)) (hq : q.cubeSum = 0)
    (hrows : ∀ r : Fin 11, let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumCoverGcd_E)) (minimumGcdRow r) q
      p.1 ≠ 0 ∨ p.2 ≠ 0) :
    ∃ family : Finset (Fin 11 → MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_K),
      ∀ (t : σ → p2m_FourCubes_MinimumCoverGcd_E) (s : TestVariable → p2m_FourCubes_MinimumCoverGcd_E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (q.map (eval t) = minimumTestH.map (eval s) ∨
          q.map (eval t) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r, (P r).eval (toK ∘ t) =
          toK ((minimumSelectedGcd minimumTestH r).eval s) := by sorry























end FourCubes.Minimum
