-- Prove2me | Theorems.hex_86.hex_cf.Thm_Lyu2026GHZDepth_uniform_isCovering
-- name    : Lyu2026GHZDepth.uniform_isCovering
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:09:01.077356+00:00
-- url     : https://prove2.me/theorems/86cf83c6-50fb-5c8f-8afd-d17388638af3
-- title:
--   Uniform weights 1/(2^(m-1) - 1) form a covering (Hong, Gao and Yan)
-- statement:
--   For 1 <= k < N, y_A = 1/(2^(m-1) - 1) with m = ceil(N/k) is a k-covering.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Comparison with Hong-Gao-Yan

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem uniform_isCovering {N k : ℕ} (hk : 1 ≤ k) (hkN : k < N) :
    IsCovering N k (fun _ => 1 / ((2 : ℝ) ^ (minBlocks N k - 1) - 1)) := by
  sorry

end Lyu2026GHZDepth
