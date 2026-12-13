-- Prove2me | Theorems.hex_86.hex_7c.Thm_Erdos1056_chunk_15
-- name    : Erdos1056.chunk_15
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:33.46+00:00
-- url     : https://prove2.me/theorems/867ca904-cf39-5f6e-80bb-7faeaaf1afbe
-- title:
--   Product of the integers in [11009984, 11242337) mod 34614961
-- statement:
--   $$\prod_{11009984 \le x < 11242337} x \equiv 14186767 \pmod{34614961}.$$
--
--   _Role:_ piece 16 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_15 : (∏ x ∈ Ico 11009984 11242337, x) % 34614961 = 14186767 := by sorry
