-- Prove2me | Theorems.hex_b2.hex_f0.Thm_WangZeng2026_tournament_no_partition
-- name    : WangZeng2026.tournament_no_partition
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:11:03.346707+00:00
-- url     : https://prove2.me/theorems/b2f05ced-6dd5-5ee2-ab8c-a263c7ae31db
-- title:
--   The tournament on Z/(2k+3) has no (k,1)-partition, so F(k,1) >= k + 2
-- statement:
--   For every k, tournament k (out-degree k + 1) has no (k,1)-partition.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Section 5, the tournament example

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem tournament_no_partition (k : ℕ) : ¬ HasPartition (tournament k) k 1 := by
  sorry

end WangZeng2026
