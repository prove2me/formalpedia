-- Prove2me | Theorems.hex_4e.hex_e8.Thm_Zhang2026SptLpt_branch1_strictMonoOn
-- name    : Zhang2026SptLpt.branch1_strictMonoOn
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:59.438888+00:00
-- url     : https://prove2.me/theorems/4ee88462-c04d-5c19-82f4-56517cc930ed
-- title:
--   Corollary 1 proof: the first branch is strictly increasing
-- statement:
--   v -> 2(v+1)/(v+2) is strictly increasing on v >= 1.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 4, proof of Corollary 1

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem branch1_strictMonoOn :
    StrictMonoOn (fun v : ℝ => 2 * (v + 1) / (v + 2)) (Set.Ici 1) := by
  sorry

end Zhang2026SptLpt
