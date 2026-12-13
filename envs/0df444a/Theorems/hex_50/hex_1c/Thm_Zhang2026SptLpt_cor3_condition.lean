-- Prove2me | Theorems.hex_50.hex_1c.Thm_Zhang2026SptLpt_cor3_condition
-- name    : Zhang2026SptLpt.cor3_condition
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:10.800808+00:00
-- url     : https://prove2.me/theorems/501c3e18-94fb-5b82-9e15-f2233198c7ec
-- title:
--   Corollary 3 proof: S > s_m when h = 1
-- statement:
--   For m >= 2 positive speeds, (2*1 - 1) s_m < S.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 6.2, proof of Corollary 3

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem cor3_condition {m : ℕ} (s : Fin m → ℝ) (hm : 2 ≤ m) (hs : ∀ i, 0 < s i) :
    (2 * 1 - 1 : ℝ) * s ⟨m - 1, by omega⟩ < ∑ i, s i := by
  sorry

end Zhang2026SptLpt
