-- Prove2me | Theorems.hex_70.hex_b1.Thm_BuenoPerez2026_tau_strictMono
-- name    : BuenoPerez2026.tau_strictMono
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:27:04.847744+00:00
-- url     : https://prove2.me/theorems/70b10666-5c27-57ab-a97a-586212f1df06
-- title:
--   tau_n is strictly increasing for n >= 4
-- statement:
--   For n >= 4, tau_n < tau_(n+1).
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Supplementary fact; Section 1 notes that the minimum tends to one

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem tau_strictMono (n : ℕ) (hn : 4 ≤ n) : tau n < tau (n + 1) := by
  sorry

end BuenoPerez2026
