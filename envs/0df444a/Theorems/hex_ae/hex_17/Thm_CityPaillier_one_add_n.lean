-- Prove2me | Theorems.hex_ae.hex_17.Thm_CityPaillier_one_add_n
-- name    : CityPaillier.one_add_n
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:01.741495+00:00
-- url     : https://prove2.me/theorems/ae17b791-4631-520b-8a5f-a1bbbd571e88
-- title:
--   The element $1+n$: binomial formula, order $n^s$ modulo $n^{s+1}$, admissible base
-- statement:
--   Throughout, $n = pq$ for distinct primes $p, q$ with $\gcd(n,(p-1)(q-1)) = 1$, $\lambda = \operatorname{lcm}(p-1,q-1)$ and $L(u) = \lfloor (u-1)/n\rfloor$. Then
--
--   $$(1+n)^x \equiv 1 + xn \pmod{n^2}\quad\text{for all } x \in \mathbb N,\qquad \operatorname{ord}_{n^{s+1}}(1+n) = n^s\quad\text{for all } s \ge 0,$$
--
--   and $g = 1+n$ is an admissible Paillier base: it is a unit modulo $n^2$ and $L((1+n)^\lambda \bmod n^2)$ is prime to $n$.
--
--   This is the arithmetic of the canonical base used by Paillier and by Damgård–Jurik: $1+n$ generates the subgroup of order $n^s$ of $(\mathbb Z/n^{s+1})^*$ on which discrete logarithms are easy.
-- source:
--   P. Paillier, Public-key cryptosystems based on composite degree residuosity classes, EUROCRYPT 1999, https://doi.org/10.1007/3-540-48910-X_16; I. Damgård and M. Jurik, A generalisation, a simplification and some applications of Paillier's probabilistic public-key system, PKC 2001, https://doi.org/10.1007/3-540-44586-2_9, Section 3

import Mathlib
import Definitions.hex_d0.hex_8c.Def_CityPaillier

namespace CityPaillier

/-- **The element `1 + n`.** In `ZMod (n ^ 2)`, `(1 + n) ^ x = 1 + x n` for every `x`;
`1 + n` has order exactly `n ^ s` in `ZMod (n ^ (s + 1))` for every `s`; and `1 + n` is an
admissible Paillier base. -/
theorem one_add_n (N : Modulus) :
    (∀ x : ℕ, (1 + (N.n : ZMod (N.n ^ 2))) ^ x = 1 + (x : ZMod (N.n ^ 2)) * N.n) ∧
    (∀ s : ℕ, orderOf (1 + (N.n : ZMod (N.n ^ (s + 1)))) = N.n ^ s) ∧
    ValidBase N (1 + (N.n : ZMod (N.n ^ 2))) := by sorry

end CityPaillier
