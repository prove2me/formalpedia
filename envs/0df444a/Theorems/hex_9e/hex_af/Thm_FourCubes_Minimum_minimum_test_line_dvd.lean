-- Prove2me | Theorems.hex_9e.hex_af.Thm_FourCubes_Minimum_minimum_test_line_dvd
-- name    : FourCubes.Minimum.minimum_test_line_dvd
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:38:47.529457+00:00
-- url     : https://prove2.me/theorems/9eafe42a-745d-543f-b6a2-7cb48bceb37c
-- title:
--   Joining-line factor divides both test-family entries
-- statement:
--   Under an injective coefficient map from the integral Eisenstein ring to K, if row r selects the joining line through i,j, its joining-line polynomial divides both selected entries of the test-family row over K.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumTestFamily.lean#L695-L730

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
import Theorems.hex_c5.hex_54.Thm_FourCubes_Minimum_minimum_line_no_exceptional_factor
import Theorems.hex_58.hex_95.Thm_FourCubes_Minimum_minimum_rowPair_line_dvd

set_option autoImplicit false

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial







































section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)























end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)



























/-- Each line coordinate divides both selected test polynomials in the
original fifteen-variable ring over the coefficient field. -/
theorem minimum_test_line_dvd (hf : Function.Injective f) (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) :
    let d := minimumLinePolynomial (f QuadraticAlgebra.omega) i j
    let q := minimumTestRow f r
    d ∣ q.1 ∧ d ∣ q.2 := by sorry



















































end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum
