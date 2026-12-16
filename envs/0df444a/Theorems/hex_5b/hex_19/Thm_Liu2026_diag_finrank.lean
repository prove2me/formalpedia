-- Prove2me | Theorems.hex_5b.hex_19.Thm_Liu2026_diag_finrank
-- name    : Liu2026.diag_finrank
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:58:47.562587+00:00
-- url     : https://prove2.me/theorems/5b198638-b281-5334-8423-01a772b0382d
-- title:
--   Proposition 3: the diagonal algebra has complex dimension n
-- statement:
--   The space of diagonal n x n complex matrices has complex dimension n.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Proposition 3

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem diag_finrank (n : ℕ) : Module.finrank ℂ (diagAlg n) = n := by
  sorry

end Liu2026
