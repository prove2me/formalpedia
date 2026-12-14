-- Prove2me | Theorems.hex_58.hex_95.Thm_FourCubes_Minimum_minimum_rowPair_line_dvd
-- name    : FourCubes.Minimum.minimum_rowPair_line_dvd
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:34:34.884387+00:00
-- url     : https://prove2.me/theorems/58957f17-1dd9-53ed-b799-fa04168047f7
-- title:
--   Joining-line determinant divides both selected row factors
-- statement:
--   Let f map the integral Eisenstein ring into a commutative ring R where 2 is a unit. If row r selects the joining line through base points i,j and the mapped determinant of these points with the fixed pencil direction is a unit, the determinant with arbitrary v divides both entries of the selected row pair at v.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGcdTable.lean#L605-L626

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



















set_option maxHeartbeats 600000 in
/-- The determinant of a joining line divides both selected cubics after
substitution into any ring where 2 and the transverse determinant are units. -/
theorem minimum_rowPair_line_dvd {R : Type*} [CommRing R] (f : p2m_FourCubes_MinimumGcdTable_E →+* R)
    (h2 : IsUnit (2 : R)) (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) (v : Triple R)
    (hd : IsUnit (f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection))) :
    let d := lineDet (mapTriple f (integralMinimumBasePoint i)) (mapTriple f (integralMinimumBasePoint j)) v
    let pair := minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r) v
    d ∣ pair.1 ∧ d ∣ pair.2 := by sorry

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
