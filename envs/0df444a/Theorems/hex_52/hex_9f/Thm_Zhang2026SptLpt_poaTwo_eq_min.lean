-- Prove2me | Theorems.hex_52.hex_9f.Thm_Zhang2026SptLpt_poaTwo_eq_min
-- name    : Zhang2026SptLpt.poaTwo_eq_min
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:37.307639+00:00
-- url     : https://prove2.me/theorems/529f1cd9-c506-5d21-a055-db3a8905205f
-- title:
--   Theorem 2: the PoA formula is the smaller branch
-- statement:
--   For v >= 1, poaTwo v = min(2(v+1)/(v+2), (v+2)/(v+1)).
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 4, (two-upper) and Theorem 2

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem poaTwo_eq_min (v : ℝ) (hv : 1 ≤ v) :
    poaTwo v = min (2 * (v + 1) / (v + 2)) ((v + 2) / (v + 1)) := by
  sorry

end Zhang2026SptLpt
