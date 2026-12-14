-- Prove2me | Theorems.hex_67.hex_d8.Thm_BuenoPerez2026_disc_not_square
-- name    : BuenoPerez2026.disc_not_square
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:26:16.82652+00:00
-- url     : https://prove2.me/theorems/67d86f54-c90d-5647-b6db-eed0dc333008
-- title:
--   For n >= 4 the discriminant (n-2)^2 + 4 is strictly between consecutive squares
-- statement:
--   For n >= 4, (n-2)^2 < (n-2)^2 + 4 < (n-1)^2, so (n-2)^2 + 4 is not a perfect square.
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Supplementary fact about tau_n (not stated in the paper)

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem disc_not_square (n : ℕ) (hn : 4 ≤ n) :
    (n - 2) ^ 2 < (n - 2) ^ 2 + 4 ∧ (n - 2) ^ 2 + 4 < (n - 1) ^ 2 ∧
      ¬IsSquare ((n - 2) ^ 2 + 4) := by
  sorry

end BuenoPerez2026
