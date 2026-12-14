-- Prove2me | Theorems.hex_b7.hex_6b.Thm_FourCubes_Minimum_primitive_normalized_pair_correction
-- name    : FourCubes.Minimum.primitive_normalized_pair_correction
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:38:49.5896+00:00
-- url     : https://prove2.me/theorems/b76b0854-ca0e-5d3f-8c9d-bb4c5e4a7ef0
-- title:
--   Only three ramified exponents occur in a primitive normalized pair correction
-- statement:
--   In a unique factorization domain with ω²+ω+1=0 and λ=1−ω prime, let d divide both normalized pair factors a,c in the equations x+y=ga, z+w=gc, with each normalized factor dividing the opposite pair's other-factor product. If the quadruple is primitive in the sense that every common divisor divides 1, then d=λ^k u for k∈{0,1,2} and a unit u.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumArithmetic.lean#L366-L393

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
import Theorems.hex_3c.hex_32.Thm_FourCubes_Minimum_bounded_single_prime_correction
import Theorems.hex_18.hex_63.Thm_FourCubes_Minimum_eisenstein_ramified_pair
import Theorems.hex_cc.hex_90.Thm_FourCubes_Minimum_primitive_pair_prime_divides_three

set_option autoImplicit false

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum


















































/-- The normalized selected factors x+y and z+w at a primitive hit
produce only the three ramified correction exponents. -/
theorem primitive_normalized_pair_correction {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {ω g a c d x y z w : R}
    (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (hda : d ∣ a) (hdc : d ∣ c)
    (hleft : x+y = g*a) (hright : z+w = g*c)
    (hleftRest : c ∣ (x+ω*y)*(x+ω^2*y))
    (hrightRest : a ∣ (z+ω*w)*(z+ω^2*w))
    (hprim : ∀ q : R, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    ∃ k : Fin 3, ∃ u : Rˣ, d = (1-ω)^k.val * (u : R) := by sorry













































end FourCubes.Minimum
