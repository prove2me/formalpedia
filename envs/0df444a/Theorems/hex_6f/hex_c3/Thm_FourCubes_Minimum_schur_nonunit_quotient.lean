-- Prove2me | Theorems.hex_6f.hex_c3.Thm_FourCubes_Minimum_schur_nonunit_quotient
-- name    : FourCubes.Minimum.schur_nonunit_quotient
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:47:59.012111+00:00
-- url     : https://prove2.me/theorems/6fc30362-3ca4-5f71-86a4-0bf99244e5bd
-- title:
--   Nonunit quotient in a polynomial progression
-- statement:
--   For an integer polynomial f of positive degree and a nonzero integer modulus M, there exist integers a,t,q with f(a+M f(a)t)=f(a)q, q≡1 mod M and |q|≠1.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumSchurPolynomial.lean#L9-L56

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FourCubes.Minimum

open Polynomial

/-- Schur's construction for an arbitrary nonconstant integer polynomial.
The modulus lists the primes to be avoided via its prime factors. -/
theorem schur_nonunit_quotient (f : ℤ[X]) (hf : 0 < f.natDegree)
    (modulus : ℤ) (hm : modulus ≠ 0) :
    ∃ a t quotient : ℤ,
      f.eval (a + modulus * f.eval a * t) = f.eval a * quotient ∧
      quotient ≡ 1 [ZMOD modulus] ∧ quotient.natAbs ≠ 1 := by sorry



end FourCubes.Minimum
