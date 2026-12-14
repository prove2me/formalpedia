-- Prove2me | Theorems.hex_cc.hex_4f.Thm_BuenoPerez2026_tau_asymp
-- name    : BuenoPerez2026.tau_asymp
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:27:16.764127+00:00
-- url     : https://prove2.me/theorems/cc4f6a41-6887-5d1e-8f57-cb27298cbd92
-- title:
--   tau_n = 1 - 1/n + O(n^-2), with |tau_n - (1 - 1/n)| <= 4/n^2
-- statement:
--   For n >= 4, |tau_n - (1 - 1/n)| <= 4/n^2, an explicit form of the expansion min beta = 1 - 1/n + O(n^-2).
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Section 1, display after Theorem 1.1

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem tau_asymp (n : ℕ) (hn : 4 ≤ n) :
    |tau n - (1 - 1 / (n : ℝ))| ≤ 4 / (n : ℝ) ^ 2 := by
  sorry

end BuenoPerez2026
