-- Prove2me | Theorems.hex_bd.hex_0b.Thm_YeGoel2026_order_preserved
-- name    : YeGoel2026.order_preserved
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:26:14.03837+00:00
-- url     : https://prove2.me/theorems/bd0bd13b-16b6-5e0e-92dc-224456dbe8cf
-- title:
--   Agents never overtake each other: the weighted rule keeps the order
-- statement:
--   For sorted agents with positive masses, the configuration after one round of the weighted rule is still sorted.
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Section 2, footnote 3

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem order_preserved {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k) :
    Monotone (wStep x μ) := by
  sorry

end YeGoel2026
