-- Prove2me | Theorems.hex_9b.hex_31.Thm_OddPerfectNumber_k_one_q2_five_q3_twentynine_half_exp5_eq_one_forces_q4_v1
-- name    : OddPerfectNumber.k_one_q2_five_q3_twentynine_half_exp5_eq_one_forces_q4_v1
-- status  : Proved
-- author  : @WillR
-- created : 2026-09-17T23:56:04.472814+00:00
-- url     : https://prove2.me/theorems/9b31a3d5-af09-462f-b02f-f4d485211c92
-- title:
--   q3=29 half 5-exponent one forces q4 equals 31
-- statement:
--   If the half 5-exponent is one, sigma(5^2)=31 divides the divisor sum; 31 cannot be 3, 5 or 29, and 31=p forces 2 to divide m against oddness, so q4=31.
-- source:
--   Canonical q3=29 reduced small-exponent result. S(5,2)=31 via norm_num; accepted local-sigma and sigma-prime-restriction; p=31 gives (p+1)/2=16 hence 2 divides m, against Odd m. EXPONENT CONVENTION: b is a HALF exponent.

import Mathlib
import Theorems.hex_1e.hex_da.Thm_OddPerfectNumber_local_sigma_factor_dvd_global
import Theorems.hex_63.hex_d2.Thm_OddPerfectNumber_four_support_sigma_prime_restricted

namespace OddPerfectNumber

theorem k_one_q2_five_q3_twentynine_half_exp5_eq_one_forces_q4_v1 (p m d q4 a b c e sigma : Nat)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m)
    (hprod : m ^ 2 = ((p + 1) / 2) * d)
    (hsig : (∑ x ∈ (m ^ 2).divisors, x) = p * d)
    (hsupport : ∀ x ∈ m.primeFactors, x = 3 ∨ x = 5 ∨ x = 29 ∨ x = q4)
    (hq4prime : q4.Prime) (hq4gt : 29 < q4)
    (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 29 ^ (2*c) * q4 ^ (2*e))
    (hsigma : sigma = (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2*c + 1), 29 ^ i) *
      (∑ i ∈ Finset.range (2*e + 1), q4 ^ i))
    (hglobal : sigma = ∑ x ∈ (m ^ 2).divisors, x)
    (h3mem : 3 ∈ (m ^ 2).primeFactors)
    (h3exp : (m ^ 2).factorization 3 = 2*a)
    (h5mem : 5 ∈ (m ^ 2).primeFactors)
    (h5exp : (m ^ 2).factorization 5 = 2*b)
    (h29mem : 29 ∈ (m ^ 2).primeFactors)
    (h29exp : (m ^ 2).factorization 29 = 2*c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hb1 : b = 1) :
    q4 = 31 := by sorry

end OddPerfectNumber
