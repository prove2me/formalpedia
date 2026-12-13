-- Prove2me | Theorems.hex_8a.hex_ba.Thm_Erdos1056_chunk_19
-- name    : Erdos1056.chunk_19
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:39.12456+00:00
-- url     : https://prove2.me/theorems/8abac75d-8661-51b1-af98-2ea6bacbcccb
-- title:
--   Product of the integers in [12800792, 13849368) mod 34614961
-- statement:
--   $$\prod_{12800792 \le x < 13849368} x \equiv 19840110 \pmod{34614961}.$$
--
--   _Role:_ piece 20 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_19 : (∏ x ∈ Ico 12800792 13849368, x) % 34614961 = 19840110 := by sorry
