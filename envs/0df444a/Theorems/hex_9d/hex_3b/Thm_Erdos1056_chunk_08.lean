-- Prove2me | Theorems.hex_9d.hex_3b.Thm_Erdos1056_chunk_08
-- name    : Erdos1056.chunk_08
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:27.729435+00:00
-- url     : https://prove2.me/theorems/9d3bfeba-f5d0-5992-acea-1d0f246f7281
-- title:
--   Product of the integers in [4448850, 5497426) mod 34614961
-- statement:
--   $$\prod_{4448850 \le x < 5497426} x \equiv 8195138 \pmod{34614961}.$$
--
--   _Role:_ piece 9 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_08 : (∏ x ∈ Ico 4448850 5497426, x) % 34614961 = 8195138 := by sorry
