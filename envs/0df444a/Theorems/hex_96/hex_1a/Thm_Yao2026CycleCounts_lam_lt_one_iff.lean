-- Prove2me | Theorems.hex_96.hex_1a.Thm_Yao2026CycleCounts_lam_lt_one_iff
-- name    : Yao2026CycleCounts.lam_lt_one_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:00.574034+00:00
-- url     : https://prove2.me/theorems/961af697-2b50-5106-b654-0f638dcde86c
-- title:
--   Corollary 2.2: lambda < 1 iff c < c_crit = (1-alpha)/2^alpha
-- statement:
--   For alpha < 1, lambda < 1 exactly when c < (1-alpha)/2^alpha.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Section 2, Corollary 2.2

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem lam_lt_one_iff {c α : ℝ} (hα1 : α < 1) : lam c α < 1 ↔ c < (1 - α) / 2 ^ α := by
  sorry

end Yao2026CycleCounts
