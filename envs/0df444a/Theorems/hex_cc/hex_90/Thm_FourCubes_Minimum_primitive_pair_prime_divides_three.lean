-- Prove2me | Theorems.hex_cc.hex_90.Thm_FourCubes_Minimum_primitive_pair_prime_divides_three
-- name    : FourCubes.Minimum.primitive_pair_prime_divides_three
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:37:54.421421+00:00
-- url     : https://prove2.me/theorems/cc9053e5-fe66-5c2c-9091-0fbbd5cabae9
-- title:
--   A common prime of normalized pair factors divides three
-- statement:
--   In an integral domain let ω²+ω+1=0. Suppose a prime q divides a,c in the normalized pair equations x+y=ga and z+w=gc, and each normalized factor divides the product of the opposite pair's two other Eisenstein factors. If every common divisor of x,y,z,w divides 1, then q divides 3.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumArithmetic.lean#L312-L343

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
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
import Theorems.hex_05.hex_8f.Thm_FourCubes_Minimum_eisenstein_roots_distinct
import Theorems.hex_14.hex_dc.Thm_FourCubes_Minimum_reduced_pair_residue_obstruction

set_option autoImplicit false

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum














































/-- At a primitive hit, a prime common divisor of the two reduced pair
values must divide three. -/
theorem primitive_pair_prime_divides_three {R : Type*} [CommRing R] [IsDomain R]
    {ω q g a c x y z w : R} (hω : ω^2 + ω + 1 = 0) (hq : Prime q)
    (ha : q ∣ a) (hc : q ∣ c)
    (hleft : x+y = g*a) (hright : z+w = g*c)
    (hleftRest : c ∣ (x+ω*y)*(x+ω^2*y))
    (hrightRest : a ∣ (z+ω*w)*(z+ω^2*w))
    (hprim : ∀ q : R, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    q ∣ (3 : R) := by sorry

















































end FourCubes.Minimum
