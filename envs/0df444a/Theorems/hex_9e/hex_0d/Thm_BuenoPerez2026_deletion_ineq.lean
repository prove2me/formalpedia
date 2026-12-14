-- Prove2me | Theorems.hex_9e.hex_0d.Thm_BuenoPerez2026_deletion_ineq
-- name    : BuenoPerez2026.deletion_ineq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:29:19.795217+00:00
-- url     : https://prove2.me/theorems/9e0de00e-779e-5e30-b533-ec4d8fb34535
-- title:
--   Lemma 5.3 step: k/(k+d) (p-q)^2 <= (k/d) (p-r)^2 + (r-q)^2
-- statement:
--   For k, d > 0 and real p, q, r: k/(k+d) (p-q)^2 <= (k/d)(p-r)^2 + (r-q)^2 (the completing-the-square inequality behind the deletion criterion).
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Lemma 5.3

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem deletion_ineq (k d p q r : ℝ) (hk : 0 < k) (hd : 0 < d) :
    k / (k + d) * (p - q) ^ 2 ≤ k / d * (p - r) ^ 2 + (r - q) ^ 2 := by
  sorry

end BuenoPerez2026
