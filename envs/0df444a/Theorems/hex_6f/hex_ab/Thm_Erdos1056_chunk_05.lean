-- Prove2me | Theorems.hex_6f.hex_ab.Thm_Erdos1056_chunk_05
-- name    : Erdos1056.chunk_05
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:25.155411+00:00
-- url     : https://prove2.me/theorems/6fabb5c3-f9e7-506a-8870-595fefebe811
-- title:
--   Product of the integers in [3216797, 3439000) mod 34614961
-- statement:
--   $$\prod_{3216797 \le x < 3439000} x \equiv 15219198 \pmod{34614961}.$$
--
--   _Role:_ piece 6 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_05 : (∏ x ∈ Ico 3216797 3439000, x) % 34614961 = 15219198 := by sorry
