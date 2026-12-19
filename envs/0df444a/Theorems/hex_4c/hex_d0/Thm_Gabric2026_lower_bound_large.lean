-- Prove2me | Theorems.hex_4c.hex_d0.Thm_Gabric2026_lower_bound_large
-- name    : Gabric2026.lower_bound_large
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:50:14.089488+00:00
-- url     : https://prove2.me/theorems/4cd0643f-eac4-5dd8-a26e-ff1cdf925418
-- title:
--   Section 3.3: log R^all_k(n) >= log k! + c B_k(n) for n >= 4(k-1)
-- statement:
--   There is c > 0 such that log R^all_k(n) >= log k! + c (k-1)^(1/3) n^(2/3) whenever k >= 2 and n >= 4(k-1).
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Section 3.3

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem lower_bound_large : ∃ c : ℝ, 0 < c ∧ ∀ k n : ℕ, 2 ≤ k → 4 * (k - 1) ≤ n →
    Real.log (k.factorial : ℝ) + c * B k n ≤ Real.log (Rall k n : ℝ) := by
  sorry

end Gabric2026
