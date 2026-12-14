-- Prove2me | Theorems.hex_be.hex_c1.Thm_IntegerBoxSieve_card_dvd_eval_le_of_large_prime
-- name    : IntegerBoxSieve.card_dvd_eval_le_of_large_prime
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:50:45.365841+00:00
-- url     : https://prove2.me/theorems/bec12296-9798-5479-82aa-b88a2bd8358d
-- title:
--   Polynomial roots in a short integer interval modulo a large prime
-- statement:
--   Let A be an integer polynomial, p prime, 2N<p, and suppose p does not divide the leading coefficient. At most deg A integers t in [−N,N] satisfy p dividing A(t).
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/LargePrimeFiber.lean#L34-L72

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false

namespace IntegerBoxSieve

open scoped Classical



/-- A common divisor bigger than the entire coordinate interval can
contribute at most one lift for each residue root. -/
theorem card_dvd_eval_le_of_large_prime (A : Polynomial ℤ) (p N : ℕ) (hp : p.Prime)
    (hN : 2*N < p) (hA : ¬ (p : ℤ) ∣ A.leadingCoeff) :
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t => (p : ℤ) ∣ A.eval t).card) ≤
      A.natDegree := by sorry







end IntegerBoxSieve
