-- Prove2me | Theorems.hex_51.hex_ce.Thm_Gabric2026_sum_floor_sq
-- name    : Gabric2026.sum_floor_sq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:57:11.849379+00:00
-- url     : https://prove2.me/theorems/51ce8269-e0e8-50b2-8284-6fffae52cc5c
-- title:
--   Proof of Lemma 4: sum_{j=2}^d floor(d/j)^2 <= 3d^2/4
-- statement:
--   For every natural number d, 4 sum_{j=2}^{d} floor(d/j)^2 <= 3 d^2.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Proof of Lemma 4

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem sum_floor_sq (d : ℕ) : 4 * ∑ j ∈ Finset.Icc 2 d, (d / j) ^ 2 ≤ 3 * d ^ 2 := by
  sorry

end Gabric2026
