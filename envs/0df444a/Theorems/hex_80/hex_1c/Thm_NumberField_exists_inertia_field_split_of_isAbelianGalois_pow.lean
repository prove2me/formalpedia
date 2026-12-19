-- Prove2me | Theorems.hex_80.hex_1c.Thm_NumberField_exists_inertia_field_split_of_isAbelianGalois_pow
-- name    : NumberField.exists_inertia_field_split_of_isAbelianGalois_pow
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T02:05:25.437663+00:00
-- url     : https://prove2.me/theorems/801c1dbf-ee38-5b8c-8d82-4b912ad14da3
-- title:
--   exists inertia field split of isAbelianGalois pow
-- statement:
--   Let $p\ne q$ be primes, $L/\mathbb{Q}$ abelian Galois of degree $p^m$ with $e_q(L)\mid q-1$, and $F\subseteq L$ of degree $p^a$ totally ramified at $q$ with $p^a$ the exact power of $p$ dividing $q-1$. Then the inertia field $E'$ of $q$ in $L$ satisfies: $E'$ is abelian of $p$-power degree, unramified at $q$, unramified at every prime where $L$ is, and $E'F=L$.
-- source:
--   Kronecker-Weber style reduction step (inertia field of an abelian p-power extension); child lemma of NumberField.exists_isUnramifiedIn_le_sup_of_prime_ne

import Mathlib
open NumberField

theorem NumberField.exists_inertia_field_split_of_isAbelianGalois_pow {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) (L F : IntermediateField ℚ Ω) [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L]
    [FiniteDimensional ℚ F] (hFL : F ≤ L) (m : ℕ) (hLm : Module.finrank ℚ L = p ^ m)
    (hFd : Module.finrank ℚ F = p ^ ((q - 1).factorization p))
    (hFe : (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) = p ^ ((q - 1).factorization p))
    (hLe : (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 L) ∣ q - 1) :
    ∃ E' : IntermediateField ℚ Ω, E' ≤ L ∧ FiniteDimensional ℚ E' ∧ IsAbelianGalois ℚ E' ∧
      Module.finrank ℚ E' ∣ Module.finrank ℚ L ∧
      Algebra.IsUnramifiedIn (𝓞 E') (Ideal.span {(q : ℤ)}) ∧
      (∀ ℓ : ℕ, ℓ.Prime → Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(ℓ : ℤ)}) →
        Algebra.IsUnramifiedIn (𝓞 E') (Ideal.span {(ℓ : ℤ)})) ∧
      E' ⊔ F = L := by sorry
