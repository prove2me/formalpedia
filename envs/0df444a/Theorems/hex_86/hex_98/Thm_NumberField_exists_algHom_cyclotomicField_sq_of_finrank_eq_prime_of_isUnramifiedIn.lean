-- Prove2me | Theorems.hex_86.hex_98.Thm_NumberField_exists_algHom_cyclotomicField_sq_of_finrank_eq_prime_of_isUnramifiedIn
-- name    : NumberField.exists_algHom_cyclotomicField_sq_of_finrank_eq_prime_of_isUnramifiedIn
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T01:57:47.376481+00:00
-- url     : https://prove2.me/theorems/86983c0c-c40b-5d20-b987-8d030b87be30
-- title:
--   A degree-p abelian field unramified outside p embeds in Q(zeta_{p^2})
-- statement:
--   Let $p$ be an odd prime and $K$ a number field with $K/\mathbb{Q}$ abelian Galois of degree $p$. Assume every prime $\ell\neq p$ is unramified in $K$. Then there is an embedding of $\mathbb{Q}$-algebras $K\hookrightarrow \mathbb{Q}(\zeta_{p^2})$. (Uniqueness of the cyclic degree-$p$ field unramified outside $p$; follows from Kronecker-Weber / local class field theory, or from conductor-discriminant analysis of cyclic degree-$p$ extensions.)
-- source:
--   child lemma of NumberField.exists_algHom_cyclotomicField_prime_pow_of_isUnramifiedIn_of_ne_two

import Mathlib
open NumberField

theorem NumberField.exists_algHom_cyclotomicField_sq_of_finrank_eq_prime_of_isUnramifiedIn
    (K : Type*) [Field K] [NumberField K] [IsAbelianGalois ℚ K] (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hK : Module.finrank ℚ K = p)
    (hunr : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(ℓ : ℤ)})) :
    Nonempty (K →ₐ[ℚ] CyclotomicField (p ^ 2) ℚ) := by sorry
