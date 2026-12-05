-- Prove2me | Theorems.hex_c5.hex_d7.Thm_Ideal_eq_ker_algebraMap_localization_atPrime_of_mem_minimalPrimes
-- name    : Ideal.eq_ker_algebraMap_localization_atPrime_of_mem_minimalPrimes
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:13.692456+00:00
-- url     : https://prove2.me/theorems/c5d7d4e9-8682-5957-993e-043c7a5f33a2
-- title:
--   A minimal prime is the kernel of localization at a prime above it
-- statement:
--   Let $Q$ be a prime of $B$ with $B_Q$ a domain and $\mathfrak p\subseteq Q$ a minimal prime. Then $\mathfrak p$ is the kernel of $B\to B_Q$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 25.1 (tag 00EU), p. 49. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem Ideal.eq_ker_algebraMap_localization_atPrime_of_mem_minimalPrimes
    {B : Type*} [CommRing B] (Q : Ideal B) [Q.IsPrime] [IsDomain (Localization.AtPrime Q)]
    {p : Ideal B} (hp : p ∈ minimalPrimes B) (hpQ : p ≤ Q) :
    p = RingHom.ker (algebraMap B (Localization.AtPrime Q)) := by sorry
