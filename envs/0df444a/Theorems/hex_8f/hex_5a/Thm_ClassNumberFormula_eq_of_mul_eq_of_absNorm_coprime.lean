-- Prove2me | Theorems.hex_8f.hex_5a.Thm_ClassNumberFormula_eq_of_mul_eq_of_absNorm_coprime
-- name    : ClassNumberFormula.eq_of_mul_eq_of_absNorm_coprime
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T12:12:38.732625+00:00
-- url     : https://prove2.me/theorems/8f5ac0a3-c21e-4db8-8c89-f907c13af186
-- title:
--   Uniqueness of the m/n norm factorization when gcd(m,n)=1
-- statement:
--   If $\gcd(m,n)=1$ and $I_1 J_1=I_2 J_2$ with $N I_i=m$ and $N J_i=n$, then $I_1=I_2$ and $J_1=J_2$.
--
--   The prime factors of an ideal of norm $m$ are supported on primes above primes dividing $m$, and likewise for $n$; coprimality of $m,n$ separates the two supports.
--
--   **Formalization Note** Uniqueness half of the fixed-norm ideal product bijection.
-- source:
--   CNF e9; CRT/UFD ideal norms; hexagon:2611.01108v1; Mathlib Ideal.absNorm map_mul

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem eq_of_mul_eq_of_absNorm_coprime (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hmn : Nat.Coprime m n)
    (I₁ J₁ I₂ J₂ : Ideal (𝓞 K))
    (hI₁ : Ideal.absNorm I₁ = m) (hJ₁ : Ideal.absNorm J₁ = n)
    (hI₂ : Ideal.absNorm I₂ = m) (hJ₂ : Ideal.absNorm J₂ = n)
    (h : I₁ * J₁ = I₂ * J₂) :
    I₁ = I₂ ∧ J₁ = J₂ := by sorry

end ClassNumberFormula
