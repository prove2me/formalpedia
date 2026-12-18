-- Prove2me | Theorems.hex_d4.hex_bf.Thm_TaoFivePrimes_even_goldbach_verified_to_12e9
-- name    : TaoFivePrimes.even_goldbach_verified_to_12e9
-- status  : Open
-- author  : @joaobasso
-- created : 2026-12-18T06:02:03.961976+00:00
-- url     : https://prove2.me/theorems/d4bf8fc5-abfb-58a6-88bb-0227fbf183c6
-- title:
--   Even Goldbach verified up to $1.2\cdot 10^{10}$
-- statement:
--   Every even integer $n$ with
--   $$4 \le n \le 1.2\cdot 10^{10}$$
--   is the sum of two primes: there are primes $p, q$ with $n = p + q$.
--
--   This is the even Goldbach conjecture restricted to a finite range. It is a special case of the numerical verifications of Richstein (every even $4 \le n \le 4\cdot 10^{14}$) and of Oliveira e Silva, Herzog and Pardi (every even $4 \le n \le 4\cdot 10^{18}$), and is therefore implied by the open platform node [`TaoFivePrimes.even_goldbach_verified`](p2m:theorem/5247b31b-05f6-40f5-87b2-e5ce7b0e51f3), whose range is about $33{,}000$ times longer.
--
--   Its role: together with the proved results [`WeakGoldbach.three_odd_primes_ge_10pow27`](p2m:theorem/03a3f003-9a68-4b79-866e-245c16acd539) (odd $n \ge 10^{27}$ is a sum of three odd primes) and [`TaoFivePrimes.prime_in_short_interval`](p2m:theorem/602f3710-00dc-45f9-9fe3-d647bb5bcfb7) (a prime in $[x - x/(2.8\cdot 10^7),\, x]$ for $x \ge 1.1\cdot 10^{10}$), this finite verification is the only missing input for the mission goal [`TaoFivePrimes.five_primes`](p2m:theorem/59fb46ad-4ec0-4c68-9838-319eb070efdd). The bound $1.2\cdot 10^{10}$ is dictated by the threshold $1.1\cdot 10^{10}$ of the short-interval theorem, with a small margin. In block terms it covers the first $12{,}000$ blocks of $10^6$ consecutive integers, instead of the $4\cdot 10^8$ blocks behind `even_goldbach_verified`.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4·10^14, Math. Comp. 70 (2001), 1745–1749 (main result, restricted to n ≤ 1.2·10^10); T. Oliveira e Silva, S. Herzog, S. Pardi, Empirical verification of the even Goldbach conjecture and computation of prime gaps up to 4·10^18, Math. Comp. 83 (2014), 2033–2060. Range chosen to match the 1.1·10^10 threshold of Ramaré–Saouter (TaoFivePrimes.prime_in_short_interval) as used in Tao, arXiv:1201.6656, Section 1.

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Nat.Even

namespace TaoFivePrimes

theorem even_goldbach_verified_to_12e9 (n : ℕ) (h4 : 4 ≤ n) (hN : n ≤ 12 * 10 ^ 9) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  sorry

end TaoFivePrimes
