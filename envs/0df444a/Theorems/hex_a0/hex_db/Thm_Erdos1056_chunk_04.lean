-- Prove2me | Theorems.hex_a0.hex_db.Thm_Erdos1056_chunk_04
-- name    : Erdos1056.chunk_04
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:25.917105+00:00
-- url     : https://prove2.me/theorems/a0db2be4-eac4-58f2-8770-a3c3ecfbd4b8
-- title:
--   Product of the integers in [2168221, 3216797) mod 34614961
-- statement:
--   $$\prod_{2168221 \le x < 3216797} x \equiv 5309217 \pmod{34614961}.$$
--
--   _Role:_ piece 5 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_04 : (∏ x ∈ Ico 2168221 3216797, x) % 34614961 = 5309217 := by sorry
