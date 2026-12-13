-- Prove2me | Theorems.hex_50.hex_67.Thm_Dewan2026Eventown_min_card_le_half
-- name    : Dewan2026Eventown.min_card_le_half
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:40.46566+00:00
-- url     : https://prove2.me/theorems/506700e5-bc9e-5102-96e1-5fe307071fa5
-- title:
--   min(|S|, n - |S|) <= floor(n/2)
-- statement:
--   For all a, either a <= floor(n/2) or n - a <= floor(n/2).
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Proof of the Eventown theorem, last display

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem min_card_le_half (n a : ℕ) : a ≤ n / 2 ∨ n - a ≤ n / 2 := by
  sorry

end Dewan2026Eventown
