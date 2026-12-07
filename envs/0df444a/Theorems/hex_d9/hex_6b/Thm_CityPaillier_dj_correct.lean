-- Prove2me | Theorems.hex_d9.hex_6b.Thm_CityPaillier_dj_correct
-- name    : CityPaillier.dj_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:03.174649+00:00
-- url     : https://prove2.me/theorems/d96bbe5f-2a0b-5cd6-8a2b-7e03d758df39
-- title:
--   Correctness of Damgård–Jurik decryption
-- statement:
--   Throughout, $n = pq$ for distinct primes $p, q$ with $\gcd(n,(p-1)(q-1)) = 1$, $\lambda = \operatorname{lcm}(p-1,q-1)$ and $L(u) = \lfloor (u-1)/n\rfloor$. Fix $s$ with $s < p$ and $s < q$, let $d = \lambda\cdot(\lambda^{-1} \bmod n^s)$ (so $d \equiv 0 \bmod \lambda$, $d \equiv 1 \bmod n^s$), and let $\mathsf{Extract}$ be the Damgård–Jurik algorithm computing $i$ from $a = (1+n)^i \bmod n^{s+1}$: starting from $i = 0$, for $j = 1,\dots,s$ set $t_1 = L(a \bmod n^{j+1})$, $t_2 = i$ and, for $k = 2,\dots,j$, $i \leftarrow i-1$, $t_2 \leftarrow t_2 i \bmod n^j$, $t_1 \leftarrow t_1 - t_2 n^{k-1}/k! \bmod n^j$; then $i \leftarrow t_1$. For all $m \in \mathbb Z/n^s$ and $r \in (\mathbb Z/n)^*$,
--
--   $$\mathsf{Extract}\big(\big((1+n)^m r^{n^s}\big)^d \bmod n^{s+1}\big) = m.$$
--
--   The hypothesis $s < p, q$ makes each $k!$ ($k \le s$) invertible modulo $n^j$.
-- source:
--   I. Damgård and M. Jurik, A generalisation, a simplification and some applications of Paillier's probabilistic public-key system, PKC 2001, https://doi.org/10.1007/3-540-44586-2_9, Section 3 (decryption algorithm)

import Mathlib
import Definitions.hex_d0.hex_8c.Def_CityPaillier

namespace CityPaillier

/-- **Correctness of Damgård–Jurik decryption (DJ01, Section 3).** If both prime factors of
`n` exceed `s` (so that `k!` is invertible modulo `n ^ j` for `k ≤ s`), then raising
`(1 + n) ^ m r ^ (n ^ s)` to `d = λ · (λ⁻¹ mod n ^ s)` and running the extraction algorithm
recovers `m ∈ ZMod (n ^ s)`. -/
theorem dj_correct (N : Modulus) (s : ℕ) (hs : s < N.p ∧ s < N.q) (m : ZMod (N.n ^ s))
    (r : (ZMod N.n)ˣ) : djDec N s (djEnc N s m r) = m := by sorry

end CityPaillier
