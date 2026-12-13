-- Prove2me | Theorems.hex_8e.hex_8b.Thm_Lyu2026GHZDepth_xstar_bisep
-- name    : Lyu2026GHZDepth.xstar_bisep
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:53.620377+00:00
-- url     : https://prove2.me/theorems/8e8bc099-c767-5832-8b48-1a58443ec5df
-- title:
--   x*_(N-1)(N) = (2^(N-1) - 1)/(2^N - 1) (biseparability, Guhne and Seevinck)
-- statement:
--   For N >= 2, x*_(N-1)(N) = (2^(N-1) - 1)/(2^N - 1).
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Special cases after Theorem 1

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem xstar_bisep {N : ℕ} (hN : 2 ≤ N) :
    xstar N (N - 1) = (2 ^ (N - 1) - 1) / (2 ^ N - 1) := by
  sorry

end Lyu2026GHZDepth
