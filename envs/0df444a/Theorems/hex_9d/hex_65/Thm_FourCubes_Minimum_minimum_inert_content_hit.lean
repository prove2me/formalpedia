-- Prove2me | Theorems.hex_9d.hex_65.Thm_FourCubes_Minimum_minimum_inert_content_hit
-- name    : FourCubes.Minimum.minimum_inert_content_hit
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:53:42.275004+00:00
-- url     : https://prove2.me/theorems/9d65d370-05cf-51b0-bd63-101fd087dfb1
-- title:
--   minimum inert content hit
-- statement:
--   Suppose f=Dv is an integral polynomial quadruple, p is prime with p>|D(0)|, and f(t)=pq for a quadruple q with an integral Bézout identity. Suppose q has its three left pair sums and total sum nonzero modulo p, its right pair sums nonzero, and v(t) cannot equal p times any quadruple having these same pair-sum conditions. Then D is not constant, and D(t)=p with v(t)=q, or D(t)=−p with v(t)=−q.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumContent.lean#L311-L380

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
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
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial





































/-- An admissible prime-scaled primitive hit forces the content to be
`p` up to sign and the residual tuple to be the primitive target up to
the same sign. The content polynomial is nonconstant. -/
theorem minimum_inert_content_hit {σ : Type*} (f v : Quadruple (MvPolynomial σ ℤ))
    (D : MvPolynomial σ ℤ) (hfac : f = v.scale D)
    {p : ℕ} (hp : p.Prime) (hD : (D.coeff 0).natAbs < p)
    (t : σ → ℤ) (q : Quadruple ℤ)
    (hresidual : ∀ Q : Quadruple ℤ, (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum Q j) →
      (∀ j, minimumRightPairSum Q j ≠ 0) → ¬ (p : ℤ) ∣ minimumTotalSum Q →
      v.map (eval t) ≠ Q.scale (p : ℤ))
    (hqL : ∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j)
    (hqR : ∀ j, minimumRightPairSum q j ≠ 0)
    (hqS : ¬ (p : ℤ) ∣ minimumTotalSum q)
    (hbez : ∃ a b c d : ℤ, a*q.x+b*q.y+c*q.z+d*q.w = 1)
    (hhit : f.map (eval t) = q.scale (p : ℤ)) :
    (∀ c : ℤ, D ≠ C c) ∧
      ((D.eval t = (p : ℤ) ∧ v.map (eval t) = q) ∨
      (D.eval t = -(p : ℤ) ∧ v.map (eval t) = q.scale (-1))) := by sorry

end FourCubes.Minimum
