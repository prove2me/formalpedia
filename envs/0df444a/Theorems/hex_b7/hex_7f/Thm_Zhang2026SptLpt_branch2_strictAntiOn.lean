-- Prove2me | Theorems.hex_b7.hex_7f.Thm_Zhang2026SptLpt_branch2_strictAntiOn
-- name    : Zhang2026SptLpt.branch2_strictAntiOn
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:12.244987+00:00
-- url     : https://prove2.me/theorems/b77f8816-5c4d-5ecb-a0c1-d74c247a3ae0
-- title:
--   Corollary 1 proof: the second branch is strictly decreasing
-- statement:
--   v -> (v+2)/(v+1) is strictly decreasing on v >= 1.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 4, proof of Corollary 1

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem branch2_strictAntiOn :
    StrictAntiOn (fun v : ℝ => (v + 2) / (v + 1)) (Set.Ici 1) := by
  sorry

end Zhang2026SptLpt
