-- Prove2me | Theorems.hex_60.hex_63.Thm_FourCubes_Minimum_exists_inert_prime_gt
-- name    : FourCubes.Minimum.exists_inert_prime_gt
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:32:27.312938+00:00
-- url     : https://prove2.me/theorems/60631822-b035-57f9-8f9f-665d3185608a
-- title:
--   Arbitrarily large primes congruent to two modulo three
-- statement:
--   For every natural bound B there is a prime p>B with p≡2 mod 3.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumInertNorm.lean#L96-L135

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic

set_option autoImplicit false

namespace FourCubes.Minimum













/-- The elementary prime-existence argument for the class 2 modulo 3,
with an arbitrary size bound. -/
theorem exists_inert_prime_gt (bound : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ bound < p := by sorry



end FourCubes.Minimum
