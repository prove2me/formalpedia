-- Prove2me | Theorems.hex_d2.hex_72.Thm_YeGoel2026_main_cubic
-- name    : YeGoel2026.main_cubic
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:26:45.123216+00:00
-- url     : https://prove2.me/theorems/d2727ad5-0690-5dd9-88f2-348a829aa248
-- title:
--   Main theorem: a chain of n agents that needs Omega(n^3) rounds to freeze
-- statement:
--   There is c > 0 such that for arbitrarily large n there is a configuration of n agents whose interaction graph at round 0 is a chain and which still moves in every round t < c n^3 of the Hegselmann-Krause dynamics. This matches the O(n^3) upper bound.
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Theorem 1.1

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem main_cubic : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ x : Fin n → ℝ,
    IsChainConfig x ∧ ∀ t : ℕ, (t : ℝ) < c * (n : ℝ) ^ 3 → hkIter x (t + 1) ≠ hkIter x t := by
  sorry

end YeGoel2026
