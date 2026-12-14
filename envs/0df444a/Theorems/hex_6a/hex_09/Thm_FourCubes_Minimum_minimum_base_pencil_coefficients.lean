-- Prove2me | Theorems.hex_6a.hex_09.Thm_FourCubes_Minimum_minimum_base_pencil_coefficients
-- name    : FourCubes.Minimum.minimum_base_pencil_coefficients
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:33:39.407968+00:00
-- url     : https://prove2.me/theorems/6a095232-de6f-5ebf-8650-62763eace4cf
-- title:
--   First and second coefficients of a base-point pencil
-- statement:
--   For a row r, base point b_i and direction v over the integral Eisenstein ring, the pairs obtained by doubling the coefficients of degrees one and two of minimumBasePencil(r,b_i,v) equal its defined linear and quadratic sample pairs respectively.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGcdTable.lean#L1018-L1063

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

























end CubicRows

section BasePointPencils

open Polynomial





/-- The linear and quadratic samples are the corresponding coefficients
of the actual polynomial restrictions, multiplied by two. -/
theorem minimum_base_pencil_coefficients (r : Fin 11) (i : Fin 6) (v : Triple p2m_FourCubes_MinimumGcdTable_E) :
    let b := integralMinimumBasePoint i
    let p := minimumBasePencil r b v
    (2*p.1.coeff 1, 2*p.2.coeff 1) = minimumRowLinearSample r b v ∧
    (2*p.1.coeff 2, 2*p.2.coeff 2) = minimumRowQuadraticSample r b v := by sorry



end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum
