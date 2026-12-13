-- Prove2me | Theorems.hex_cf.hex_bb.Thm_ABC_consecutive_prime_powers_fixed_base
-- name    : ABC.consecutive_prime_powers_fixed_base
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-13T08:28:18.717883+00:00
-- url     : https://prove2.me/theorems/cfbbe56b-65eb-5f75-b856-6922cdbb6756
-- title:
--   Consecutive prime powers: finitely many exponents for a fixed base
-- statement:
--   For each fixed base b > 1 there are only finitely many a > 1 for which a^m + 1 = b^n has a solution in exponents m, n >= 2. This is a Siegel/Tijdeman-type finiteness statement about perfect powers in the sequence b^n - 1; it is not implied by abc (abc already bounds b) and is discharged on this platform from Catalan's theorem.
-- source:
--   T. N. Shorey and R. Tijdeman, Exponential Diophantine Equations (1986); P. Mihailescu, J. reine angew. Math. 572 (2004).

import Mathlib

set_option autoImplicit false

namespace ABC

/-- For a fixed base `b > 1`, only finitely many `a` solve `a^m + 1 = b^n` with `m, n ≥ 2`.

This is the Siegel/Tijdeman-type input (finiteness of perfect powers in the sequence
`b^n - 1`); it is not a consequence of abc, which only bounds `b`.  With Catalan's theorem
(`FCP.Diophantine.catalan_conjecture`) the set is in fact empty or a singleton. -/
theorem consecutive_prime_powers_fixed_base (b : ℕ) (hb : 1 < b) :
    {a : ℕ | 1 < a ∧ ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ a ^ m + 1 = b ^ n}.Finite := by
  sorry

end ABC
