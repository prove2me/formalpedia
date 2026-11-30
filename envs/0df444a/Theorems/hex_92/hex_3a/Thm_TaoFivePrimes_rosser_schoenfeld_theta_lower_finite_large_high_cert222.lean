-- Prove2me | Theorems.hex_92.hex_3a.Thm_TaoFivePrimes_rosser_schoenfeld_theta_lower_finite_large_high_cert222
-- name    : TaoFivePrimes.rosser_schoenfeld_theta_lower_finite_large_high_cert222
-- status  : Proved
-- author  : @lt9
-- created : 2026-09-27T18:22:10.52404+00:00
-- url     : https://prove2.me/theorems/923acd08-f06b-4db0-b503-8244470fb7f0
-- title:
--   Rosser--Schoenfeld theta lower bound: high range, sieve shard 22
-- statement:
--   Let $\theta(x)=\sum_{p\le x}\log p$ be the Chebyshev theta function ($p$ prime, $\log$ natural) and suppose the integer $B$ below satisfies $B/2^{40}\le\theta(57515676)$.
--
--   Then for every integer $n$ with $57515676\le n\le61913429$,
--
--   $$
--   (n+1)-2\sqrt{n+1}\le\theta(n),
--   $$
--
--   and moreover the accumulated lower bound $A_{22}$ computed by the certificate satisfies $A_{22}/2^{40}\le\theta(61913430)$.
--
--   This is shard $22$ of the finite endpoint certificate of the high sub-range $10^6\le t\le10^8$ in Rosser and Schoenfeld's Theorem 19, the finite verification at the integer endpoints on which the Chebyshev theta function is constant. The certificate evaluates, for a chain of windows, the exact number of primes and the sum of their offsets above the window start (a bit-parallel sieve over the 1229 primes below $10^4$), converts $\log$ at each window start into a fixed-point lower bound, and checks at every checkpoint the exact integer inequality equivalent to $(x+1)-2\sqrt{x+1}\le\theta(x)$. The hypothesis is the quantitative carry produced by the previous shard, which is what lets this shard start from a tight lower bound for $\theta$; the second conjunct is the carry it hands on. Both conjuncts are unconditional finite statements about the primes up to $10^8$.
--
--   **Formalization Note** The range is one of twelve consecutive shards covering $[10^6,10^8]$; the shards are independent Lean files (the previous carry enters as a hypothesis) and the leaf theorem chains them and splits over their ranges.
-- source:
--   J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois Journal of Mathematics 6 (1962), Theorem 19, p. 82, eq. (4.6), https://doi.org/10.1215/ijm/1255631807 (finite integer endpoint certificate, high sub-range 10^6 <= n <= 10^8, sieve shard 22 of 30)

import Mathlib.NumberTheory.Chebyshev

namespace TaoFivePrimes
theorem rosser_schoenfeld_theta_lower_finite_large_high_cert222
    (hbase : (63231974305880872934 : Real) / 2 ^ 40 <= Chebyshev.theta (57515676 : Real))
    (n : Nat) (h1 : 57515676 <= n) (h2 : n <= 61913429) :
    (((n : Real) + 1) - 2 * Real.sqrt ((n : Real) + 1) <= Chebyshev.theta (n : Real)) /\
      ((68062654158748796066 : Real) / 2 ^ 40 <= Chebyshev.theta (61913430 : Real)) := by sorry
end TaoFivePrimes
