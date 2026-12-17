-- Prove2me | Theorems.hex_c3.hex_2e.Thm_Farhat2026_ordinal_corollary
-- name    : Farhat2026.ordinal_corollary
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:55:05.38791+00:00
-- url     : https://prove2.me/theorems/c32e4c00-3797-5c33-818e-085f8ed61071
-- title:
--   Corollary 1: with r = n + h bundles, n agents may still need copies for their 1-out-of-r shares
-- statement:
--   For eps > 0, n >= 2, h >= 0 with r = n + h, log* r >= 6 and 1332 h < log* r - 3, there are two valuations of 3r goods for n agents (groups of sizes floor(n/2) and ceil(n/2)), every value positive and within eps of 1/3, every agent's 1-out-of-r maximin share equal to one, and every allocation meeting these shares uses at least one extra copy.
-- source:
--   S. Farhat, Maximin shares can require arbitrarily many extra copies, arXiv:2612.21395 (2026), Corollary 1

import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
import Mathlib

namespace Farhat2026

open Finset

theorem ordinal_corollary : ∀ ε : ℚ, 0 < ε → ∀ n h : ℕ, 2 ≤ n → 6 ≤ logStar (n + h) →
    1332 * h + 3 < logStar (n + h) →
    ∃ v₁ v₂ : Fin (3 * (n + h)) → ℚ,
      (∀ g, 0 < v₁ g ∧ |v₁ g - 1 / 3| < ε) ∧ (∀ g, 0 < v₂ g ∧ |v₂ g - 1 / 3| < ε) ∧
      (∀ a : Fin n, IsMMS (if (a : ℕ) < n / 2 then v₁ else v₂) (n + h) 1) ∧
      ∀ A : Fin n → Finset (Fin (3 * (n + h))),
        IsMMSAlloc (fun a : Fin n => if (a : ℕ) < n / 2 then v₁ else v₂) (fun _ => 1) A →
        0 < copyCost A := by
  sorry

end Farhat2026
