-- Prove2me | Theorems.hex_cc.hex_3b.Thm_Gambini2026_cor_unbounded
-- name    : Gambini2026.cor_unbounded
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:25:12.652351+00:00
-- url     : https://prove2.me/theorems/cc3b495f-eaaa-51d1-9f6f-11bc565cdb7e
-- title:
--   Corollary 4.5: the discrepancy is unbounded
-- statement:
--   For every h >= 1 there is an even k = 32 mod 36 such that v_37(s(a 37^n, a 37^n - k)) = n + 1 + h for all 1 <= a <= 36 and all large n.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Corollary 4.5

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem cor_unbounded (h : ℕ) (hh : 1 ≤ h) :
    ∃ k : ℕ, Even k ∧ k % 36 = 32 ∧ ∃ n₀ : ℕ, ∀ a n : ℕ, 1 ≤ a → a ≤ 36 → n₀ ≤ n →
      padicValNat 37 (Nat.stirlingFirst (a * 37 ^ n) (a * 37 ^ n - k)) = n + 1 + h := by
  sorry

end Gambini2026
