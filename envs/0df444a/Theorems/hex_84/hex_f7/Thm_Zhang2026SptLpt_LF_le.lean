-- Prove2me | Theorems.hex_84.hex_f7.Thm_Zhang2026SptLpt_LF_le
-- name    : Zhang2026SptLpt.LF_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:47.91554+00:00
-- url     : https://prove2.me/theorems/84f79a23-6285-5a70-b9c1-50b1e354a38d
-- title:
--   Section 5.3: L_F <= 1 + s_h/s_m
-- statement:
--   For positive speeds and 1 <= h < m, L_F(s,h) <= 1 + s_h/s_m.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 5.3, after Corollary 2

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem LF_le {m : ℕ} (s : Fin m → ℝ) (h : ℕ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i) :
    LF s h hh hhm ≤ 1 + s ⟨h - 1, by omega⟩ / s ⟨m - 1, by omega⟩ := by
  sorry

end Zhang2026SptLpt
