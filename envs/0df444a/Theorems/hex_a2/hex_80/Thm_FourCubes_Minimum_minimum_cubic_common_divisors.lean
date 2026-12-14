-- Prove2me | Theorems.hex_a2.hex_80.Thm_FourCubes_Minimum_minimum_cubic_common_divisors
-- name    : FourCubes.Minimum.minimum_cubic_common_divisors
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:03:44.276602+00:00
-- url     : https://prove2.me/theorems/a2803e9e-ac44-53a3-b208-122f8f6ec2a0
-- title:
--   minimum cubic common divisors
-- statement:
--   Under an injective map of the integral Eisenstein ring to a field K, a polynomial in three variables divides both selected cubic factors in row r exactly when it divides the defined canonical cubic factor of that row.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGcdTable.lean#L940-L982

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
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
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Theorems.hex_0e.hex_58.Thm_FourCubes_Minimum_minimum_fraction_pencil_gcd_degree
import Theorems.hex_58.hex_95.Thm_FourCubes_Minimum_minimum_rowPair_line_dvd

set_option autoImplicit false

namespace FourCubes.Minimum














































section ModularPencil

open Polynomial

attribute [local instance] FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes





























































end ModularPencil

section FractionPencil

open Polynomial





















variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]













end FractionPencil

section CubicRows

open Polynomial























/-- Before the fifteen-variable substitution the row gcd is exactly the
line equation in a line row and is a unit in an exceptional row. -/
theorem minimum_cubic_common_divisors {K : Type*} [Field K] (f : p2m_FourCubes_MinimumGcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) (g : MvPolynomial (Fin 3) K) :
    let p := minimumCubicPair (f QuadraticAlgebra.omega) r
    (g ∣ p.1 ∧ g ∣ p.2) ↔ g ∣ minimumCubicFactor f r := by sorry

end CubicRows

section BasePointPencils

open Polynomial









end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum
