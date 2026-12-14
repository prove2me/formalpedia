-- Prove2me | Theorems.hex_5c.hex_8e.Thm_Moshchevitin2026_eq_15
-- name    : Moshchevitin2026.eq_15
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:23.440146+00:00
-- url     : https://prove2.me/theorems/5c8e4bfa-09e1-56f8-b695-ef7c97658043
-- title:
--   Equations (13) to (15): P_0 = 1/8 and P_j >= c_b for every j >= 0
-- statement:
--   For an even integer b >= 2 and y = m + 1/2 with m an integer, P_0 = 1/8 and P_j >= c_b for every j >= 0.
-- source:
--   N. Moshchevitin, Disproof of the inhomogeneous version of Littlewood conjecture, arXiv:2612.15829 (2026), Equations (13) to (15)

import Definitions.hex_22.hex_94.Def_Moshchevitin2026_Defs
import Mathlib

namespace Moshchevitin2026

theorem eq_15 (b : ℕ) (hb : 2 ≤ b) (he : Even b) (y : ℝ) (hy : ∃ m : ℤ, y = m + 1 / 2) :
    Pseq b 0 y = 1 / 8 ∧ ∀ j : ℤ, 0 ≤ j → cb b ≤ Pseq b j y := by
  sorry

end Moshchevitin2026
