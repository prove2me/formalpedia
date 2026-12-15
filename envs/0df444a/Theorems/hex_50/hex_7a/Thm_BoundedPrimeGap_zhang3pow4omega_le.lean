-- Prove2me | Theorems.hex_50.hex_7a.Thm_BoundedPrimeGap_zhang3pow4omega_le
-- name    : BoundedPrimeGap.zhang3pow4omega_le
-- status  : Proved
-- author  : @amenyxia
-- created : 2026-12-15T14:02:09.761001+00:00
-- url     : https://prove2.me/theorems/507a2104-2853-531e-83ee-285142148eb0
-- title:
--   $3^{\omega(q)/4} \le q^{1/2}$ for $q \ge 2$ (Zhang root-count bound)
-- statement:
--   For every natural number $q \ge 2$, writing $\omega(q)$ for the number of distinct prime factors of $q$, one has $3^{\omega(q)/4} \le q^{1/2}$. Proof sketch: the product of the distinct primes of $q$ divides $q$, so $2^{\omega(q)} \le q$; then $3^{\omega} \le 4^{\omega} = (2^{\omega})^2 \le q^2$, and taking fourth roots gives the claim.
-- source:
--   Zhang's proof of bounded gaps between primes, Type III Lemma 12 estimate, fourth-root step

import Mathlib

namespace BoundedPrimeGap
theorem zhang3pow4omega_le (q : ℕ) (hq : 2 ≤ q) :
    (3:ℝ) ^ ((q.primeFactors.card : ℝ) / 4) ≤ (q:ℝ) ^ ((1:ℝ) / 2) := by sorry
end BoundedPrimeGap
