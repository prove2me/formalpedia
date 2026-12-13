-- Prove2me | Theorems.hex_d4.hex_96.Thm_Zhang2026SptLpt_branch_diff
-- name    : Zhang2026SptLpt.branch_diff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:24.121779+00:00
-- url     : https://prove2.me/theorems/d4966dca-4ff0-537f-9271-576b8447bd73
-- title:
--   Theorem 2: difference of the two branches
-- statement:
--   2(v+1)/(v+2) - (v+2)/(v+1) = (v^2 - 2)/((v+1)(v+2)) for v >= 0.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 4, (two-upper)

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem branch_diff (v : ℝ) (hv : 0 ≤ v) :
    2 * (v + 1) / (v + 2) - (v + 2) / (v + 1) = (v ^ 2 - 2) / ((v + 1) * (v + 2)) := by
  sorry

end Zhang2026SptLpt
