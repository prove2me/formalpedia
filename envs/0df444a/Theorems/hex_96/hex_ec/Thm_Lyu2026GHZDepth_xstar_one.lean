-- Prove2me | Theorems.hex_96.hex_ec.Thm_Lyu2026GHZDepth_xstar_one
-- name    : Lyu2026GHZDepth.xstar_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:30.679982+00:00
-- url     : https://prove2.me/theorems/96ecfb54-6925-57da-952a-db6ef9a86258
-- title:
--   x*_1(N) = 1/(2^(N-1) + 1) (full separability, Dur and Cirac)
-- statement:
--   For N >= 2, x*_1(N) = 1/(2^(N-1) + 1).
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Special cases after Theorem 1

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem xstar_one {N : ℕ} (hN : 2 ≤ N) : xstar N 1 = 1 / (2 ^ (N - 1) + 1) := by
  sorry

end Lyu2026GHZDepth
