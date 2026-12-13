-- Prove2me | Theorems.hex_b5.hex_70.Thm_Erdos1056_chunk_00
-- name    : Erdos1056.chunk_00
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:25.847597+00:00
-- url     : https://prove2.me/theorems/b5708bba-175f-528b-9363-5cb61611e32a
-- title:
--   Product of the integers in [1, 45567) mod 34614961
-- statement:
--   $$\prod_{1 \le x < 45567} x \equiv 33919633 \pmod{34614961}.$$
--
--   _Role:_ piece 1 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_00 : (∏ x ∈ Ico 1 45567, x) % 34614961 = 33919633 := by sorry
