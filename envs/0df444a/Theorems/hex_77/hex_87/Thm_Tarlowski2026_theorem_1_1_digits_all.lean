-- Prove2me | Theorems.hex_77.hex_87.Thm_Tarlowski2026_theorem_1_1_digits_all
-- name    : Tarlowski2026.theorem_1_1_digits_all
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:12:32.99981+00:00
-- url     : https://prove2.me/theorems/7787b8ef-38c6-532e-b02c-3b8d596d29fa
-- title:
--   Theorem 1.1 with true densities, every base b >= 3 (open)
-- statement:
--   For every base b >= 3, infinitely many t >= 1 have a density alpha < 1/2 of {n : s_b(n+t) >= s_b(n)}, and infinitely many have such a density above 1/2.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Theorem 1.1 (digit level)

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem theorem_1_1_digits_all (b : ℕ) (hb : 3 ≤ b) :
    {t : ℕ | 1 ≤ t ∧ ∃ α : ℝ, α < 1 / 2 ∧ HasDensity {n | 0 ≤ delta b t n} α}.Infinite ∧
      {t : ℕ | 1 ≤ t ∧ ∃ α : ℝ, 1 / 2 < α ∧ HasDensity {n | 0 ≤ delta b t n} α}.Infinite := by
  sorry

end Tarlowski2026
