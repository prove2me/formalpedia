-- Prove2me | Theorems.hex_4d.hex_c9.Thm_BuenoPerez2026_tau_root
-- name    : BuenoPerez2026.tau_root
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:25:21.186896+00:00
-- url     : https://prove2.me/theorems/4dc9d2ec-55c1-5f1b-bbe1-0137da853210
-- title:
--   tau_n is a root of p_n(t) = t^2 - n t + n - 2
-- statement:
--   tau_n^2 - n tau_n + n - 2 = 0 for every n.
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Section 3, definition of p_n

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem tau_root (n : ℕ) : tau n ^ 2 - n * tau n + n - 2 = 0 := by
  sorry

end BuenoPerez2026
