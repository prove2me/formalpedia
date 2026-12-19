-- Prove2me | Theorems.hex_67.hex_fa.Thm_NumberField_ramificationIdxIn_dvd_sub_one_of_isAbelianGalois_pow
-- name    : NumberField.ramificationIdxIn_dvd_sub_one_of_isAbelianGalois_pow
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T01:58:05.002044+00:00
-- url     : https://prove2.me/theorems/67faaa0d-f7b7-51a1-8288-75afbf81f59a
-- title:
--   Tame ramification index of an abelian p-power extension of Q divides q-1
-- statement:
--   Let p and q be distinct primes and E a finite abelian Galois extension of Q of degree p^k. Then the ramification index of every prime of E above q divides q-1. (The inertia group at q is a p-group, so it is tame, and the tame inertia of an abelian extension of Q embeds into F_q^* via sigma -> sigma(pi)/pi.)
-- source:
--   child lemma of NumberField.exists_isUnramifiedIn_le_sup_of_prime_ne

import Mathlib
open NumberField

theorem NumberField.ramificationIdxIn_dvd_sub_one_of_isAbelianGalois_pow {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (E : IntermediateField ℚ Ω) [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    (k : ℕ) (hE : Module.finrank ℚ E = p ^ k) :
    (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 E) ∣ q - 1 := by sorry
