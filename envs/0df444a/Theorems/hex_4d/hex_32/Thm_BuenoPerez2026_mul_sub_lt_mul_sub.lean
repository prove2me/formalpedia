-- Prove2me | Theorems.hex_4d.hex_32.Thm_BuenoPerez2026_mul_sub_lt_mul_sub
-- name    : BuenoPerez2026.mul_sub_lt_mul_sub
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:29:32.8095+00:00
-- url     : https://prove2.me/theorems/4d32ab5e-a6b5-57de-aaef-e480843f31f8
-- title:
--   t (N - t) is strictly increasing for t <= N/2
-- statement:
--   If s < t <= N/2 then s (N - s) < t (N - t); used for t in [0, N/2] in the final step.
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Section 5, final step

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem mul_sub_lt_mul_sub (N s t : ℝ) (hst : s < t) (ht : t ≤ N / 2) :
    s * (N - s) < t * (N - t) := by
  sorry

end BuenoPerez2026
