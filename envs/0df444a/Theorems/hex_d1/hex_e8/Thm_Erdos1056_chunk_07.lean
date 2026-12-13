-- Prove2me | Theorems.hex_d1.hex_e8.Thm_Erdos1056_chunk_07
-- name    : Erdos1056.chunk_07
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:22.085071+00:00
-- url     : https://prove2.me/theorems/d1e831c0-ef83-5861-bc89-0638edcbf200
-- title:
--   Product of the integers in [3614661, 4448850) mod 34614961
-- statement:
--   $$\prod_{3614661 \le x < 4448850} x \equiv 1 \pmod{34614961}.$$
--
--   _Role:_ piece 8 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_07 : (∏ x ∈ Ico 3614661 4448850, x) % 34614961 = 1 := by sorry
