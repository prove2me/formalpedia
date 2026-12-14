-- Prove2me | Theorems.hex_93.hex_0a.Thm_FourCubes_Minimum_minimum_integral_pencil_common_degree_le
-- name    : FourCubes.Minimum.minimum_integral_pencil_common_degree_le
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:36:56.157533+00:00
-- url     : https://prove2.me/theorems/930a82d2-ee2f-545d-8b81-7944e6b269aa
-- title:
--   Integral common-divisor degree bound for the eleven pencil rows
-- statement:
--   For each row r, every polynomial g over the integral Eisenstein ring dividing both members of its fixed pencil pair has natural degree at most one if the row has a joining line, and at most zero otherwise.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGcdTable.lean#L488-L529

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
import Theorems.hex_a5.hex_ac.Thm_FourCubes_Minimum_factor_degrees_of_full_specialization

set_option autoImplicit false

namespace FourCubes.Minimum














































section ModularPencil

open Polynomial

attribute [local instance] FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes



























































/-- The integral pencil has no common factor of degree larger than the
degree in the manuscript. Reduction keeps the full cubic degree, so it
also keeps the degree of every factor of the first polynomial. -/
theorem minimum_integral_pencil_common_degree_le (r : Fin 11)
    (g : Polynomial p2m_FourCubes_MinimumGcdTable_E)
    (ha : g ∣ (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).1)
    (hb : g ∣ (minimumPencilPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdTable_E) r).2) :
    g.natDegree ≤ if (minimumGcdRow r).linePair.isSome then 1 else 0 := by sorry

end ModularPencil

section FractionPencil

open Polynomial





















variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]













end FractionPencil

section CubicRows

open Polynomial

























end CubicRows

section BasePointPencils

open Polynomial









end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum
