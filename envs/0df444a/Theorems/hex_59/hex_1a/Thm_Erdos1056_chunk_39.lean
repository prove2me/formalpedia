-- Prove2me | Theorems.hex_59.hex_1a.Thm_Erdos1056_chunk_39
-- name    : Erdos1056.chunk_39
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:51.186661+00:00
-- url     : https://prove2.me/theorems/591a5a26-01cb-52ad-bf70-ede832e57e04
-- title:
--   Product of the integers in [31102701, 32151277) mod 34614961
-- statement:
--   $$\prod_{31102701 \le x < 32151277} x \equiv 7439404 \pmod{34614961}.$$
--
--   _Role:_ piece 40 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_39 : (∏ x ∈ Ico 31102701 32151277, x) % 34614961 = 7439404 := by sorry
