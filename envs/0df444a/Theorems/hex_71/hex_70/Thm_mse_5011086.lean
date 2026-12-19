-- Prove2me | Theorems.hex_71.hex_70.Thm_mse_5011086
-- name    : mse_5011086
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-18T13:18:38.381489+00:00
-- url     : https://prove2.me/theorems/71706415-0058-5ec7-a52c-b663121eeca9
-- title:
--   mse:5011086
-- statement:
--   Lean 4.33.1 formalization of mse:5011086.
-- source:
--   mse-5011086

import Mathlib

theorem mse_5011086 : ∀ n : ℕ, 1 < n →
    ((∃ k : ℕ, 3*n + 1 = 2^k) ↔
    (∃ j : ℕ, 1 < j ∧ n = (4^j - 1) / 3)) := by sorry
