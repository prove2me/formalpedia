-- Prove2me | Theorems.hex_8f.hex_24.Thm_NearlyOptimalListLabeling_corollary27
-- name    : NearlyOptimalListLabeling.corollary27
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T22:02:18.358519+00:00
-- url     : https://prove2.me/theorems/8f245876-42a4-52f0-a884-86248d267f48
-- title:
--   Corollary 27 — from half-full insertion to filling the array
-- statement:
--   If the half-full insertion regime has a nondecreasing amortized expected cost bound $t(n)\ge1$, there is a policy filling an initially empty array of $n$ slots at amortized expected cost
--   $$
--   O(t(n)\log n)
--   $$
--   per insertion.
--
--   The online policy handles every fixed prefix of length at most $n$.
--
--   **Formalization note.** The nondecreasing function is defined on all natural numbers and satisfies $t\ge1$, including at zero, while both array guarantees use positive sizes. The logarithm is clipped at small sizes. The conclusion controls every insertion prefix up to full occupancy.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, Appendix A, p. 35. https://arxiv.org/pdf/2405.00807v1#page=36

import Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem

namespace NearlyOptimalListLabeling

theorem corollary27 (t : ℕ → ℝ) (hm : Monotone t) (ht : ∀ n, 1 ≤ t n)
    (hhalf : HalfArrayBound t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → BatchBound n 0 n (C * t n * logSize n) := by sorry

end NearlyOptimalListLabeling
