-- Prove2me | Theorems.hex_d8.hex_f4.Thm_JezernikReineke2026_dim_gap
-- name    : JezernikReineke2026.dim_gap
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:58:00.490802+00:00
-- url     : https://prove2.me/theorems/d8f417dd-fbd2-557c-8aca-4179b25a8a21
-- title:
--   Theorem 3.4 proof: d(n - 2d) >= (n - 1)/2 for 1 <= d < n/2
-- statement:
--   For 1 <= d and 2d < n, (n - 1)/2 <= d(n - 2d).
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.3, proof of Theorem 3.4

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem dim_gap (n d : ℕ) (hd : 1 ≤ d) (hdn : 2 * d < n) :
    ((n : ℝ) - 1) / 2 ≤ d * ((n : ℝ) - 2 * d) := by
  sorry

end JezernikReineke2026
