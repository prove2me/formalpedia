-- Prove2me | Theorems.hex_c6.hex_43.Thm_Zhang2026SptLpt_gfun_ge
-- name    : Zhang2026SptLpt.gfun_ge
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:29.881415+00:00
-- url     : https://prove2.me/theorems/c64391b2-fe1a-562b-a3ef-f92a644a3407
-- title:
--   Theorem 3 proof: g_i(R,p) >= s_i R - p
-- statement:
--   For all R, p: g_i(R,p) >= s_i R - p.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 5.1, proof of Theorem 3

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem gfun_ge {m : ℕ} (s : Fin m → ℝ) (i : Fin m) (R p : ℝ) : s i * R - p ≤ gfun s i R p := by
  sorry

end Zhang2026SptLpt
