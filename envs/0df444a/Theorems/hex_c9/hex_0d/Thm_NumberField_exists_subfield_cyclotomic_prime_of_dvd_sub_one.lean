-- Prove2me | Theorems.hex_c9.hex_0d.Thm_NumberField_exists_subfield_cyclotomic_prime_of_dvd_sub_one
-- name    : NumberField.exists_subfield_cyclotomic_prime_of_dvd_sub_one
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T02:05:25.310822+00:00
-- url     : https://prove2.me/theorems/c90db284-7761-564c-ba7b-5bd785865d8f
-- title:
--   exists subfield cyclotomic prime of dvd sub one
-- statement:
--   Let $q$ be a prime and $d$ a divisor of $q-1$. In an algebraically closed field $\Omega$ of characteristic zero containing $\mathbb{Q}$ there is a subfield $F$ of $\mathbb{Q}(\zeta_q)$ of degree $d$ over $\mathbb{Q}$, abelian Galois, totally ramified at $q$ with ramification index $d$ and unramified at every other prime.
-- source:
--   Kronecker-Weber style reduction step (inertia field of an abelian p-power extension); child lemma of NumberField.exists_isUnramifiedIn_le_sup_of_prime_ne

import Mathlib
open NumberField

theorem NumberField.exists_subfield_cyclotomic_prime_of_dvd_sub_one {Ω : Type*} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω]
    (q : ℕ) (hq : q.Prime) (d : ℕ) (hd : d ∣ q - 1) :
    ∃ F : IntermediateField ℚ Ω, FiniteDimensional ℚ F ∧ IsAbelianGalois ℚ F ∧
      Module.finrank ℚ F = d ∧
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) = d ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ q → Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(ℓ : ℤ)})) ∧
      Nonempty (F →ₐ[ℚ] CyclotomicField q ℚ) := by sorry
