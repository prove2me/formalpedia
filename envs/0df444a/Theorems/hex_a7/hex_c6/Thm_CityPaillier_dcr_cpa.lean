-- Prove2me | Theorems.hex_a7.hex_c6.Thm_CityPaillier_dcr_cpa
-- name    : CityPaillier.dcr_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:01.055843+00:00
-- url     : https://prove2.me/theorems/a7c6d5bf-8cab-5174-bc25-90b434f378ed
-- title:
--   IND-CPA security of Paillier encryption from DCR (exact reduction)
-- statement:
--   Throughout, $n = pq$ for distinct primes $p, q$ with $\gcd(n,(p-1)(q-1)) = 1$, $\lambda = \operatorname{lcm}(p-1,q-1)$ and $L(u) = \lfloor (u-1)/n\rfloor$. For a unit $g$ modulo $n^2$ and an IND-CPA adversary $\mathcal A$ (which sees $g$, chooses $m_0, m_1 \in \mathbb Z/n$, receives $g^{m_b} r^n$ for uniform $b$ and $r \in (\mathbb Z/n)^*$, and guesses $b$), let $\mathcal B = \mathsf{cpaRed}(g,\mathcal A)$ be the fixed black-box reduction that on input $z$ samples $b$, runs $\mathcal A$ on $g^{m_b} z$ and outputs $1$ iff $\mathcal A$ guesses $b$. Then
--
--   $$\Big|2\Pr[\mathcal A \text{ wins}] - 1\Big| \;=\; 2\,\Big|\Pr[\mathcal B(r^n) = 1] - \Pr[\mathcal B(u) = 1]\Big|,$$
--
--   with $r \leftarrow (\mathbb Z/n)^*$ and $u \leftarrow (\mathbb Z/n^2)^*$. Hence Paillier's scheme is semantically secure under the decisional composite residuosity assumption.
--
--   Formalization note: adversaries are computationally unbounded with finite coin spaces and the bound is exact for every modulus.
-- source:
--   P. Paillier, Public-key cryptosystems based on composite degree residuosity classes, EUROCRYPT 1999, https://doi.org/10.1007/3-540-48910-X_16, Section 4, semantic security of Scheme 1 under DCRA

import Mathlib
import Definitions.hex_d0.hex_8c.Def_CityPaillier

namespace CityPaillier

/-- **IND-CPA security from DCR (Pai99, §4).** For every unit base `g` and every
IND-CPA adversary `A`, the IND-CPA advantage of `A` is exactly twice the DCR advantage of the
fixed reduction `cpaRed g A`. -/
theorem dcr_cpa (N : Modulus) (g : ZMod (N.n ^ 2)) (hg : IsUnit g) (A : CPAAdv N.n) :
    advCPA N g A = 2 * advDCR N (cpaRed g A) := by sorry

end CityPaillier
