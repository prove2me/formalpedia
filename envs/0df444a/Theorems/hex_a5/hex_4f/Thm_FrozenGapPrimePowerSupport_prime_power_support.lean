-- Prove2me | Theorems.hex_a5.hex_4f.Thm_FrozenGapPrimePowerSupport_prime_power_support
-- name    : FrozenGapPrimePowerSupport.prime_power_support
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:16:14.576518+00:00
-- url     : https://prove2.me/theorems/a54fe2ff-b52e-5226-bb44-a0f5b1cb20c0
-- title:
--   Prime divisors of the homogenized cyclotomic value Phi_{q^r}(2^K, 3^p)
-- statement:
--   Let $q$ be prime, $r\ge1$, $K\ge1$, $p\ge0$, and put $m=q^{r-1}$ and $M=\sum_{j<q}(2^K)^{jm}(3^p)^{(q-1-j)m}$, the homogenized cyclotomic value $\Phi_{q^r}(2^K,3^p)$. Then (1) every prime $\ell\ne q$ dividing $M$ satisfies $q^r\mid\ell-1$; (2) $q^2\nmid M$; (3) if $c\ne0$ and every prime factor of $|c|$ is less than $q^r$, then $\gcd(M,|c|)$ divides $q$. Proof: for a prime $\ell\ne q$ dividing $M$, $\ell\nmid6$ and $x=2^K/3^p$ in $\mathbb F_\ell$ satisfies $x^{q^r}=1\ne x^{q^{r-1}}$, so its order is $q^r$ and $q^r\mid\ell-1$; the $q$-part is a direct computation modulo $q^2$. Then a common prime of $M$ and $c$ other than $q$ would be at least $q^r+1$, contradicting the hypothesis on $c$. This discharges the gcd hypothesis of the aligned-block periodicity theorem for prime-power macro lengths.
-- source:
--   Collatz frozen-gap project (private), prime-power support lemma.

import Mathlib

namespace FrozenGapPrimePowerSupport
theorem prime_power_support (q r K p : ℕ) (hq : q.Prime) (hr : 1 ≤ r) (hK : 1 ≤ K) :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ q →
      ℓ ∣ ∑ j ∈ Finset.range q, (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1)) →
      q ^ r ∣ ℓ - 1) ∧
    ¬ q ^ 2 ∣ ∑ j ∈ Finset.range q,
      (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1)) ∧
    (∀ c : ℤ, c ≠ 0 → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ c.natAbs → ℓ < q ^ r) →
      Nat.gcd (∑ j ∈ Finset.range q,
        (2 ^ K) ^ (j * q ^ (r - 1)) * (3 ^ p) ^ ((q - 1 - j) * q ^ (r - 1))) c.natAbs ∣ q) := by sorry
end FrozenGapPrimePowerSupport
