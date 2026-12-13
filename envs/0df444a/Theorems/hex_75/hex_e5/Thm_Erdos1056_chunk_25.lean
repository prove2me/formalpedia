-- Prove2me | Theorems.hex_75.hex_e5.Thm_Erdos1056_chunk_25
-- name    : Erdos1056.chunk_25
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:44.471317+00:00
-- url     : https://prove2.me/theorems/75e52d9d-2a28-57a4-8680-912602b3fcec
-- title:
--   Product of the integers in [18784811, 19833387) mod 34614961
-- statement:
--   $$\prod_{18784811 \le x < 19833387} x \equiv 2296037 \pmod{34614961}.$$
--
--   _Role:_ piece 26 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_25 : (∏ x ∈ Ico 18784811 19833387, x) % 34614961 = 2296037 := by sorry
