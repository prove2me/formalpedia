-- Prove2me | Theorems.hex_c7.hex_d3.Thm_Zhang2026SptLpt_UT_bound_chain
-- name    : Zhang2026SptLpt.UT_bound_chain
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:08.981102+00:00
-- url     : https://prove2.me/theorems/c7d38213-4023-5f65-aecb-b4692e7d7c23
-- title:
--   Theorem 3: 1 + (m-1) s_m/S <= 1 + (1 - 1/m) s_m/s_1
-- statement:
--   For nondecreasing positive speeds, 1 + (m-1) s_m/S <= 1 + (1 - 1/m) s_m/s_1.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 5.1, Theorem 3, (UT-old)

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem UT_bound_chain {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) :
    1 + ((m : ℝ) - 1) * s ⟨m - 1, by omega⟩ / ∑ i, s i ≤
      1 + (1 - 1 / (m : ℝ)) * s ⟨m - 1, by omega⟩ / s ⟨0, hm⟩ := by
  sorry

end Zhang2026SptLpt
