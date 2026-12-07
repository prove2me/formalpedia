-- Prove2me | Theorems.hex_80.hex_c4.Thm_CityPaillier_correct
-- name    : CityPaillier.correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:03.853663+00:00
-- url     : https://prove2.me/theorems/80c444fd-3537-5489-8a78-4d3831882a04
-- title:
--   Correctness of Paillier decryption
-- statement:
--   Throughout, $n = pq$ for distinct primes $p, q$ with $\gcd(n,(p-1)(q-1)) = 1$, $\lambda = \operatorname{lcm}(p-1,q-1)$ and $L(u) = \lfloor (u-1)/n\rfloor$. For every admissible base $g$ (a unit modulo $n^2$ with $\gcd(L(g^\lambda \bmod n^2), n) = 1$), every $m \in \mathbb Z/n$ and every $r \in (\mathbb Z/n)^*$,
--
--   $$\frac{L\big((g^m r^n)^\lambda \bmod n^2\big)}{L\big(g^\lambda \bmod n^2\big)} \equiv m \pmod n.$$
--
--   This is the decryption equation of Paillier's Scheme 1.
-- source:
--   P. Paillier, Public-key cryptosystems based on composite degree residuosity classes, EUROCRYPT 1999, https://doi.org/10.1007/3-540-48910-X_16, Section 4, Scheme 1 (decryption)

import Mathlib
import Definitions.hex_d0.hex_8c.Def_CityPaillier

namespace CityPaillier

/-- **Correctness of Paillier decryption.** For every admissible base `g`, every message
`m ∈ ZMod n` and every `r ∈ (ZMod n)ˣ`, `L((g ^ m r ^ n) ^ λ) / L(g ^ λ) = m` in `ZMod n`. -/
theorem correct (N : Modulus) (g : ZMod (N.n ^ 2)) (hg : ValidBase N g) (m : ZMod N.n)
    (r : (ZMod N.n)ˣ) : dec N g (enc N g m r) = m := by sorry

end CityPaillier
