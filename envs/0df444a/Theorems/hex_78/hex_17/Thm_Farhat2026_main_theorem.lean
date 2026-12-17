-- Prove2me | Theorems.hex_78.hex_17.Thm_Farhat2026_main_theorem
-- name    : Farhat2026.main_theorem
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:54:06.132816+00:00
-- url     : https://prove2.me/theorems/7817d964-c460-508b-8801-e98e0fcbdb03
-- title:
--   Theorem 1: with two valuations, MMS allocations can need (log* n - 3)/444 extra copies
-- statement:
--   For every eps > 0 and every n with log* n >= 6 there are two additive valuations of 3n goods, given to the first floor(n/2) agents and the remaining agents, with every value positive and within eps of 1/3, each valuation having a partition of the goods into n triples worth exactly one, such that every agent has maximin share one but every MMS allocation uses at least (log* n - 3)/444 extra copies.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Theorem 1

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem main_theorem : ∀ ε : ℚ, 0 < ε → ∀ n : ℕ, 6 ≤ logStar n →
    ∃ v₁ v₂ : Fin (3 * n) → ℚ,
      (∀ g, 0 < v₁ g ∧ |v₁ g - 1 / 3| < ε) ∧ (∀ g, 0 < v₂ g ∧ |v₂ g - 1 / 3| < ε) ∧
      (∃ f : Fin (3 * n) → Fin n,
        ∀ j, (partBundle f j).card = 3 ∧ bundleValue v₁ (partBundle f j) = 1) ∧
      (∃ f : Fin (3 * n) → Fin n,
        ∀ j, (partBundle f j).card = 3 ∧ bundleValue v₂ (partBundle f j) = 1) ∧
      (∀ a : Fin n, IsMMS (if (a : ℕ) < n / 2 then v₁ else v₂) n 1) ∧
      ∀ A : Fin n → Finset (Fin (3 * n)),
        IsMMSAlloc (fun a : Fin n => if (a : ℕ) < n / 2 then v₁ else v₂) (fun _ => 1) A →
        ((logStar n : ℚ) - 3) / 444 ≤ copyCost A := by
  sorry

end Farhat2026
