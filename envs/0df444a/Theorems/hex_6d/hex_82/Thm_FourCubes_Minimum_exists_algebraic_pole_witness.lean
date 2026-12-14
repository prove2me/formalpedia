-- Prove2me | Theorems.hex_6d.hex_82.Thm_FourCubes_Minimum_exists_algebraic_pole_witness
-- name    : FourCubes.Minimum.exists_algebraic_pole_witness
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:30:05.645567+00:00
-- url     : https://prove2.me/theorems/6d827b07-0418-5da6-b624-fa4be2eab13b
-- title:
--   An algebraic pole with nonvanishing numerator and test coordinate
-- statement:
--   Let K be an algebraically closed field over Q and σ a finite set of variables. Suppose a prime polynomial p over Q divides a denominator but not a numerator, and does not divide some member H_j of a family of test polynomials. Then an assignment of the variables in K makes the denominator zero while the numerator and some H_j are both nonzero.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumInverse.lean#L105-L128

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false

/-! The integral-preimage obstruction in Section 4, once the residue
witnesses at the poles have been constructed. -/
namespace FourCubes.Minimum









/-- A prime factor of a denominator has an algebraic zero where the
reduced numerator and some test coordinate are both nonzero. -/
theorem exists_algebraic_pole_witness {σ ι K : Type*} [Finite σ] [Field K]
    [Algebra ℚ K] [IsAlgClosed K]
    (H : ι → MvPolynomial σ ℚ) (p numerator denominator : MvPolynomial σ ℚ)
    (hp : Prime p) (hd : p ∣ denominator) (hn : ¬ p ∣ numerator)
    (hH : ∃ j, ¬ p ∣ H j) :
    ∃ x : σ → K, MvPolynomial.aeval x denominator = 0 ∧
      MvPolynomial.aeval x numerator ≠ 0 ∧ ∃ j, MvPolynomial.aeval x (H j) ≠ 0 := by sorry





end FourCubes.Minimum
