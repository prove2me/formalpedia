-- Prove2me | Theorems.hex_7e.hex_ea.Thm_Tarlowski2026_theorem_1_1_digits
-- name    : Tarlowski2026.theorem_1_1_digits
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:18:10.748565+00:00
-- url     : https://prove2.me/theorems/7eea1929-b5f4-5e36-a20c-05c6a4b1d8b1
-- title:
--   Theorem 1.1 with true densities for b >= 5
-- statement:
--   For b >= 5, infinitely many t >= 1 (namely b^k (b-2)) have density of {n : s_b(n+t) >= s_b(n)} below 1/2, and infinitely many (namely b^k) above 1/2.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Theorem 1.1 (digit level)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem theorem_1_1_digits (b : ℕ) (hb : 5 ≤ b) :
    {t : ℕ | 1 ≤ t ∧ ∃ α : ℝ, α < 1 / 2 ∧ HasDensity {n | 0 ≤ delta b t n} α}.Infinite ∧
      {t : ℕ | 1 ≤ t ∧ ∃ α : ℝ, 1 / 2 < α ∧ HasDensity {n | 0 ≤ delta b t n} α}.Infinite := by
  sorry

end Tarlowski2026
