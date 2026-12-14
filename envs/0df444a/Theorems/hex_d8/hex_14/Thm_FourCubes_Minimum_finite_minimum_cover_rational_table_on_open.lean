-- Prove2me | Theorems.hex_d8.hex_14.Thm_FourCubes_Minimum_finite_minimum_cover_rational_table_on_open
-- name    : FourCubes.Minimum.finite_minimum_cover_rational_table_on_open
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:08:38.402719+00:00
-- url     : https://prove2.me/theorems/d81405ae-dcfd-51f8-b323-624006ba1d3e
-- title:
--   finite minimum cover rational table on open
-- statement:
--   For any zero-cube-sum Eisenstein polynomial quadruple, a finite family of 22 rational polynomials recovers the ordinary rational table at integral source inputs hitting the ordinary integral test quadruple up to sign, whenever its coordinates have an integral Bézout identity and each first selected row factor is nonzero.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGcdNormalization.lean#L201-L228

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
import Mathlib.RingTheory.Localization.Integer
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
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Theorems.hex_db.hex_a0.Thm_FourCubes_Minimum_coordinatePolynomial_eval
import Theorems.hex_ee.hex_7b.Thm_FourCubes_Minimum_finite_minimum_cover_canonical_family_on_open
import Theorems.hex_34.hex_7a.Thm_FourCubes_Minimum_minimum_test_ordinary_conjugation

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial



section FractionCoefficients

variable {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]





end FractionCoefficients













/-- On primitive ordinary test values in the retained open, an
arbitrary covering map recovers the rational table using one of its
finitely many polynomial maps from §5.1. -/
theorem finite_minimum_cover_rational_table_on_open {σ : Type*}
    (q : Quadruple (MvPolynomial σ p2m_FourCubes_MinimumGcdNormalization_E)) (hq : q.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → ℤ),
        (let H := minimumTestHOrdinary.map (eval s);
          ∃ u v w z : ℤ, u*H.x + v*H.y + w*H.z + z*H.w = 1) →
        (∀ r : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow r)
          (minimumTestH.map (eval (minimumOrdinaryTestInput s)))).1 ≠ 0) →
        (let H := (minimumTestHOrdinary.map (eval s)).map (Int.castRingHom p2m_FourCubes_MinimumGcdNormalization_E);
          q.map (eval fun i => (t i : p2m_FourCubes_MinimumGcdNormalization_E)) = H ∨ q.map (eval fun i => (t i : p2m_FourCubes_MinimumGcdNormalization_E)) = H.scale (-1)) →
        ∃ P ∈ family, ∀ r k,
          (P r k).eval (fun i => (t i : ℚ)) = (minimumTestRationalTable r k).eval (fun i => (s i : ℚ)) := by sorry

end FourCubes.Minimum
