-- Prove2me | Theorems.hex_8b.hex_f6.Thm_FourCubes_Minimum_finite_minimum_cover_rational_gcd_family_on_open
-- name    : FourCubes.Minimum.finite_minimum_cover_rational_gcd_family_on_open
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:05:54.666292+00:00
-- url     : https://prove2.me/theorems/8bf6a170-2ea0-5e69-a6a4-5495e7859233
-- title:
--   finite minimum cover rational gcd family on open
-- statement:
--   For any zero-cube-sum Eisenstein polynomial quadruple, a finite family of rational polynomial tables recovers the two rational coordinates of every selected test gcd at integral source inputs hitting a primitive test quadruple up to sign, provided each first selected factor at the test input is nonzero.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumCoverGcd.lean#L246-L279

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
import Theorems.hex_39.hex_ab.Thm_FourCubes_Minimum_finite_minimum_cover_rational_gcd_family

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial





















































/-- For an arbitrary cubic map, the nonzero test rows exclude any
identically zero row of the covering map. -/
theorem finite_minimum_cover_rational_gcd_family_on_open {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumCoverGcd_E)) (hq : q.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → p2m_FourCubes_MinimumCoverGcd_E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (∀ r : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow r)
          (minimumTestH.map (eval s))).1 ≠ 0) →
        (q.map (eval fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E)) = minimumTestH.map (eval s) ∨
          q.map (eval fun i => (t i : p2m_FourCubes_MinimumCoverGcd_E)) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r k, (P r k).eval (fun i => (t i : ℚ)) =
          rationalCoordinate k (fromIntegral ((minimumSelectedGcd minimumTestH r).eval s)) := by sorry

end FourCubes.Minimum
