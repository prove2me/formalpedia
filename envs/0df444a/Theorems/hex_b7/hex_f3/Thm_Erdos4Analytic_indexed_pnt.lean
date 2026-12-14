-- Prove2me | Theorems.hex_b7.hex_f3.Thm_Erdos4Analytic_indexed_pnt
-- name    : Erdos4Analytic.indexed_pnt
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T21:31:14.963342+00:00
-- url     : https://prove2.me/theorems/b7f3ed67-ea66-5df9-ad4c-fb56476d0d86
-- title:
--   Prime number theorem in nth-prime form
-- statement:
--   Let $p_n$ denote the $n$-th prime. The prime number theorem in nth-prime form asserts the asymptotic equivalence
--
--   $$
--    p_n\sim n\log n.
--   $$
--
--   In `Mathlib`, `Nat.nth Nat.Prime` enumerates primes starting at $p_0=2$; this finite shift does not affect the asymptotic equivalence. The statement uses `Asymptotics.IsEquivalent` along `Filter.atTop`.
-- source:
--   Prime number theorem, nth-prime equivalent form, https://en.wikipedia.org/wiki/Prime_number_theorem#Approximations_for_the_nth_prime_number

import Mathlib

open Filter Asymptotics Topology Real

namespace Erdos4Analytic

theorem indexed_pnt :
    (fun n : ℕ => (n.nth Nat.Prime : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) * log (n : ℝ)) := by
  sorry

end Erdos4Analytic
