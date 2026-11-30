-- Prove2me | Theorems.hex_ab.hex_5f.Thm_OddPerfectNumber_k_one_q2_five_q3_eleven_source_dispatch
-- name    : OddPerfectNumber.k_one_q2_five_q3_eleven_source_dispatch
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-14T22:42:36.17323+00:00
-- url     : https://prove2.me/theorems/ab5faf4c-7198-40c4-a516-c6c665c41ed5
-- title:
--   The 13-source dispatch for the q2=5 q3=11 branch
-- statement:
--   Once the 3-component has exponent two and the other local exponents are at least two, the forced 13 divisor of the global sigma is either the Euler prime or the fourth support prime; both cases contradict the canonical q2=5, q3=11 equations.
-- source:
--   Composition of accepted local-sigma divisibility, finite support restriction, the q4=13 abundance certificate, and the elementary p=13 support contradiction.

import Mathlib
import Theorems.hex_1e.hex_da.Thm_OddPerfectNumber_local_sigma_factor_dvd_global
import Theorems.hex_63.hex_d2.Thm_OddPerfectNumber_four_support_sigma_prime_restricted
import Theorems.hex_59.hex_17.Thm_OddPerfectNumber_k_one_q2_five_q3_eleven_q4_13_absurd_v2

namespace OddPerfectNumber

theorem k_one_q2_five_q3_eleven_source_dispatch
    (m b c e p q4 sigma d : Nat)
    (hfac : m ^ 2 = 3 ^ 2 * 5 ^ b * 11 ^ c * q4 ^ e)
    (hsigma : sigma =
      (∑ i ∈ Finset.range (2 + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (c + 1), 11 ^ i) *
      (∑ i ∈ Finset.range (e + 1), q4 ^ i))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors,
      x = 3 ∨ x = 5 ∨ x = 11 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 11 < q4)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = 2)
    (hb : 2 ≤ b) (hc : 2 ≤ c) (he : 2 ≤ e) :
    False := by
  sorry

end OddPerfectNumber
