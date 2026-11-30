-- Prove2me | Theorems.hex_80.hex_fb.Thm_OAI_Ostmann_eventual_large_kernel_prime_moment
-- name    : OAI.Ostmann.eventual_large_kernel_prime_moment
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-30T06:08:28.851985+00:00
-- url     : https://prove2.me/theorems/80fb7669-2533-4fa1-be48-6b2c0f0114e5
-- title:
--   OAI.Ostmann.eventual_large_kernel_prime_moment: intermediate lemma from OpenAI, The additive indecomposability of the primes (Ostmann's inverse Goldbach conjecture)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Ostmann.inverseGoldbach` and `OAI.Ostmann.twoInfiniteSummandsImpossible`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The additive indecomposability of the primes (Ostmann's inverse Goldbach conjecture)*, OpenAI Math Release, September 24, 2026, result family 13, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Ostmann.eventual_large_kernel_prime_moment` of [lean/OAI/NumberTheory/Ostmann/QuadraticCenter/LargeKernelFamily.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/LargeKernelFamily.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Ostmann`, with `open Filter`, `open scoped BigOperators SchwartzMap`):
--
--   ```lean
--   theorem eventual_large_kernel_prime_moment (hB : PublishedBonamiBound)
--       (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
--       (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
--       (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
--       ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
--         (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
--         T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
--         (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
--         (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
--         (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
--         (∀ s ∈ S, 4 * Q.toList.prod ^ 2 ≤ s ∧ Q.toList.prod.Coprime s) →
--         (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
--         (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
--         1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
--         1 ≤ k → 2 * k ^ 2 ≤ P.card →
--         T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
--         1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
--         (U : ℝ) ≤ Real.exp (14 * T) →
--         ∀ pick : ℕ → principalQuadraticParameters T Q.toList.prod,
--         (P.card.choose k : ℝ)⁻¹ *
--           (∑ m ∈ primeSubsetProducts P k,
--             ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
--               (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
--           (Real.exp ((9 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)) ^ (2 * l)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Ostmann.PublishedBonamiBound` and `OAI.Ostmann.QuadraticFamilyIndex` (definitions bundle `OAIQ095D001` of this split); `OAI.Ostmann.primeSubsetProducts`, `OAI.Ostmann.realJacobi` and `OAI.Ostmann.rootNormalizedCoefficient` (definitions bundle `OAIQ095D002` of this split); `OAI.Ostmann.fixedQuadraticCoefficient` (definitions bundle `OAIQ095D004` of this split); `OAI.Ostmann.principalQuadraticParameters` (definitions bundle `OAIQ095D005` of this split).
--
--   **Used by.** The proof of `OAI.Ostmann.eventual_original_witness_probability` of this split imports it.
-- source:
--   OpenAI, The additive indecomposability of the primes (Ostmann's inverse Goldbach conjecture), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 13; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/the-additive-indecomposability-of-the-primes-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/LargeKernelFamily.lean (declaration OAI.Ostmann.eventual_large_kernel_prime_moment)

import Mathlib
import Definitions.hex_f9.hex_40.Def_OAIQ095D004
import Definitions.hex_79.hex_3c.Def_OAIQ095D005

section

attribute [-instance] _root_.BernoulliRegular.instNeZeroNatHSubOfNat_solutions _root_.OAI.LargePrimeGaps.finiteSetoidFintype _root_.OAI.Ostmann.finalParityReassignmentsFintype _root_.OAI.Ostmann.finite_primeLogAtom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap

theorem eventual_large_kernel_prime_moment (hB : PublishedBonamiBound)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hH : 0 ≤ H)
    (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (P S R : Finset ℕ) (U Z k l : ℕ),
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      (Q.card : ℝ) ≤ T → (∀ p ∈ Q, 1000000 ≤ p) →
      (Q.toList.prod : ℝ) ≤ Real.exp (T / 25) →
      (∀ s ∈ S, Squarefree s) → (∀ s ∈ S, s.primeFactors ⊆ R) →
      (∀ s ∈ S, 4 * Q.toList.prod ^ 2 ≤ s ∧ Q.toList.prod.Coprime s) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      (∀ s ∈ S, s ≤ U) → (∀ p ∈ P, p ≤ Z) → (S.card : ℝ) ≤ Real.exp (14 * T) →
      1 ≤ Z → Real.exp T ≤ Cpop * T * P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      (U : ℝ) ≤ Real.exp (14 * T) →
      ∀ pick : ℕ → principalQuadraticParameters T Q.toList.prod,
      (P.card.choose k : ℝ)⁻¹ *
        (∑ m ∈ primeSubsetProducts P k,
          ‖∑ s : S, rootNormalizedCoefficient (fixedQuadraticCoefficient T Q hQ D Φ (pick m)) s *
            (realJacobi s.val m : ℂ)‖ ^ (2 * l)) ≤
        (Real.exp ((9 / 1000 : ℝ) * Q.card) + Real.exp (-10 * T)) ^ (2 * l) := by
  sorry

end Ostmann

end OAI
end
