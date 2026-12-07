-- Prove2me | Theorems.hex_d6.hex_df.Thm_CityPaillier_class_rsa
-- name    : CityPaillier.class_rsa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:11.775488+00:00
-- url     : https://prove2.me/theorems/d6dfab2b-1adf-5de2-9b55-fef77c39523c
-- title:
--   Computing composite residuosity classes reduces to RSA$[n,n]$
-- statement:
--   Throughout, $n = pq$ for distinct primes $p, q$ with $\gcd(n,(p-1)(q-1)) = 1$, $\lambda = \operatorname{lcm}(p-1,q-1)$ and $L(u) = \lfloor (u-1)/n\rfloor$. Let $I$ be an algorithm that, given $y = x^n \bmod n$, tries to output an $n$-th root of $y$ modulo $n$, and let $\mathsf{classRed}(I)$ be the fixed reduction that on $w \in \mathbb Z/n^2$ computes $y = I(w \bmod n)$ and outputs $L(w \cdot y^{-n} \bmod n^2)$. Then for base $g = 1+n$,
--
--   $$\Pr_{x \leftarrow (\mathbb Z/n)^*}\big[I(x^n)^n \equiv x^n \pmod n\big] \;\le\; \Pr_{m \leftarrow \mathbb Z/n,\; r \leftarrow (\mathbb Z/n)^*}\big[\mathsf{classRed}(I)((1+n)^m r^n) = m\big].$$
--
--   That is, Class$[n]$ (computing residuosity classes) is no harder than RSA with exponent $e = n$.
-- source:
--   P. Paillier, Public-key cryptosystems based on composite degree residuosity classes, EUROCRYPT 1999, https://doi.org/10.1007/3-540-48910-X_16, Section 3 (Class[n] ⇐ RSA[n,n])

import Mathlib
import Definitions.hex_d0.hex_8c.Def_CityPaillier

namespace CityPaillier

/-- **Class[n] ⇐ RSA[n, n] (Pai99, §3; base `1 + n`).** For every `n`-th root
finder `I` modulo `n`, the fixed reduction `classRed I` computes the residuosity class of a
uniformly random ciphertext `(1 + n) ^ m r ^ n` with probability at least the probability
that `I` extracts an `n`-th root of a uniformly random `n`-th power `x ^ n` modulo `n`. -/
theorem class_rsa (N : Modulus) (I : RootAdv N.n) :
    advRoot N I ≤ advClass N (1 + (N.n : ZMod (N.n ^ 2))) (classRed I) := by sorry

end CityPaillier
