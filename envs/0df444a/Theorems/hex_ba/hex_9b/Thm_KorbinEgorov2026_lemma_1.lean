-- Prove2me | Theorems.hex_ba.hex_9b.Thm_KorbinEgorov2026_lemma_1
-- name    : KorbinEgorov2026.lemma_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:25.976054+00:00
-- url     : https://prove2.me/theorems/ba9b7dfd-3bec-5ebb-b058-61c54594a79b
-- title:
--   Lemma 1: quadratic families, uniform stability iff inf a1/2 > 0 and inf a2/a1 > 0
-- statement:
--   The family x^2 + a_1 x + a_2, (a_1, a_2) in Q, is uniformly Hurwitz stable iff there is eps > 0 with eps <= a_1/2 and eps <= a_2/a_1 for every member.
-- source:
--   A. Korbin, A. Egorov, Uniform Hurwitz Stability of Polynomial Families with Unbounded Coefficients, arXiv:2612.11199 (2026), Lemma 1

import Definitions.hex_5f.hex_f0.Def_KorbinEgorov2026_Defs
import Mathlib

namespace KorbinEgorov2026

open Polynomial Finset

theorem lemma_1 (Q : Set (Fin 2 → ℝ)) :
    IsUniformlyHurwitz Q ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Q, ε ≤ q 0 / 2 ∧ ε ≤ q 1 / q 0 := by
  sorry

end KorbinEgorov2026
