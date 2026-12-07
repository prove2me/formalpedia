-- Prove2me | Theorems.hex_85.hex_51.Thm_CityRSA_miller
-- name    : CityRSA.miller
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:51.585327+00:00
-- url     : https://prove2.me/theorems/855152e7-1731-5acb-af0b-171c2313d55d
-- title:
--   Miller's lemma: a multiple of $\lambda(n)$ factors $n$ with probability at least $1/2$
-- statement:
--   Let $p\neq q$ be odd primes, $n=pq$, and let $k>0$ be a multiple of $\lambda(n)=\operatorname{lcm}(p-1,q-1)$; for an RSA key one can take $k=ed-1$ when $ed>1$. Write $k=2^s t$ with $t$ odd. Miller's procedure on a unit $a$ looks for the first $i<s$ with $x=a^{2^i t}\neq \pm1$ and $x^2=1$ and outputs $\gcd(x-1,n)$. Then
--   $$\Pr_{a\leftarrow(\mathbb Z/n)^\times}\bigl[\text{the output is a nontrivial factor of } n\bigr]\ \ge\ \tfrac12 .$$
--   In particular, recovering the decryption exponent $d$ is randomized-polynomial-time equivalent to factoring.
-- source:
--   G. L. Miller, Riemann's hypothesis and tests for primality, JCSS 13(3), 1976; Katz-Lindell, Introduction to Modern Cryptography, Section 9.4

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **Miller's lemma: a multiple of `λ(n)` factors `n`.** For distinct odd primes `p, q` and
every positive multiple `k` of `λ(p q) = lcm(p - 1, q - 1)` (for instance `k = e * d - 1` for
an RSA key with `e * d > 1`), Miller's procedure on a uniform unit `a` outputs a nontrivial
factor of `n = p * q` with probability at least `1/2`. -/
theorem miller (p q : ℕ) [NeZero (p * q)] (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (k : ℕ) (hk : 0 < k) (hdvd : carmichael p q ∣ k) :
    (1 : ℝ) / 2 ≤
      prob (fun a : (ZMod (p * q))ˣ => IsNontrivialFactor (p * q) (millerSplit (p * q) k a)) := by sorry

end CityRSA
