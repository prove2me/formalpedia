-- Prove2me | Theorems.hex_4a.hex_19.Thm_OddPerfectNumber_no_dris_five_sieved_five_divides
-- name    : OddPerfectNumber.no_dris_five_sieved_five_divides
-- status  : Open
-- author  : @frederico.cancado
-- created : 2026-12-18T16:28:53.808844+00:00
-- url     : https://prove2.me/theorems/4a19a69c-eb32-52ce-b3c6-f7b992306036
-- title:
--   Dris at exponent five when $5\mid m$ and $p\equiv1\pmod 7$
-- statement:
--   Let $p$ be a prime with $p\ne2$ and $p\equiv1\pmod4$. Let $m$ be an odd natural number with $p\nmid m$. Suppose $s\ge2$ is odd and is not a square, and some prime $\ell\ne3$ satisfies
--
--   $$\ell\mid p^4+p^2+1,\qquad v_\ell(s)\ \text{odd}.$$
--
--   Assume also that $3\mid m$ and $p\ne5$. Suppose further that
--
--   $$5\mid m,\quad p\equiv1\pmod7,\quad 7\nmid m,\quad 11\nmid pm$$
--
--   and one of the following alternatives holds.
--
--   1. $9\nmid m$, $13\mid pm$, $125\mid m$ and $31\nmid pm$.
--   2. $27\mid m$ and $13\nmid pm$.
--
--   Show that the two equations
--
--   $$2m^2=\sigma(p^5)s,\qquad \sigma(m^2)=p^5s$$
--
--   cannot hold simultaneously. Here $\sigma$ is the sum of the positive divisors.
--
--   This is the open case with a factor of five in the square part after imposing the necessary small prime conditions. The two alternatives distinguish whether $3$ divides $m$ exactly once or at least three times.
-- source:
--   Prove2Me, Odd Perfect Number Conjecture, https://prove2.me/theorems/7f2be7d3-65d8-4bde-bc7d-dc1c33bdea5c , OddPerfectNumber.no_dris_five_s_ge_two_not_even_nonsq_odd_val_prime, displayed pair of Dris equations, exponent 5. Open subcase of the cited theorem with 5 dividing m. Restrictions from OddPerfectNumber.six_block_prime_sieve at t=0.

import Mathlib

namespace OddPerfectNumber

theorem no_dris_five_sieved_five_divides (p m s : Nat) (hp : p.Prime)
    (hp2 : p != 2) (hp4 : p % 4 = 1) (hm : Odd m) (hpm : ¬ p ∣ m) (hs2 : 2 ≤ s)
    (hs_not_even : ¬ Even s) (hs_nsq : ¬ ∃ r, s = r ^ 2)
    (hl : ∃ ℓ : Nat, ℓ.Prime ∧ ℓ ≠ 3 ∧ ℓ ∣ p ^ 4 + p ^ 2 + 1 ∧ Odd (padicValNat ℓ s))
    (hd3 : 3 ∣ m) (hp5 : p ≠ 5) (hd5 : 5 ∣ m) (h7 : p % 7 = 1) (hn7 : ¬7 ∣ m) (hn11 : ¬11 ∣ p*m)
    (hcases : (¬9 ∣ m ∧ 13 ∣ p*m ∧ 125 ∣ m ∧ ¬31 ∣ p*m) ∨
              (27 ∣ m ∧ ¬13 ∣ p*m)) :
    ¬ (2 * m ^ 2 = (∑ d ∈ (p ^ 5).divisors, d) * s ∧
      (∑ d ∈ (m ^ 2).divisors, d) = p ^ 5 * s) := by sorry

end OddPerfectNumber
