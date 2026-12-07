-- Prove2me | Theorems.hex_95.hex_44.Thm_CityRSA_perm_iff
-- name    : CityRSA.perm_iff
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:51.865652+00:00
-- url     : https://prove2.me/theorems/9544e2db-de67-5b3d-a6d0-782f8451b1e9
-- title:
--   The RSA map $m\mapsto m^e$ is a permutation iff $\gcd(e,\lambda(n))=1$
-- statement:
--   Let $p\neq q$ be primes and $n=pq$. For every $e\in\mathbb N$, the map $m\mapsto m^e$ on $\mathbb Z/n$ is a bijection if and only if
--   $$\gcd\bigl(e,\operatorname{lcm}(p-1,q-1)\bigr)=1.$$
--   This is the condition under which RSA is a permutation, and hence a trapdoor permutation with trapdoor $d=e^{-1}\bmod\lambda(n)$.
-- source:
--   Rivest-Shamir-Adleman, CACM 1978; standard

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **RSA is a permutation exactly when `e` is coprime to `λ(n)`.** For distinct primes
`p, q`, the map `m ↦ m ^ e` on `ZMod (p * q)` is bijective if and only if
`gcd(e, lcm(p - 1, q - 1)) = 1`. -/
theorem perm_iff (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Function.Bijective (rsaEnc (p * q) e) ↔ Nat.Coprime e (carmichael p q) := by sorry

end CityRSA
