-- Prove2me | Theorems.hex_8e.hex_aa.Thm_Erdos1056_chunk_18
-- name    : Erdos1056.chunk_18
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:38.932561+00:00
-- url     : https://prove2.me/theorems/8eaa3361-91bd-52e1-94da-80567673b1a7
-- title:
--   Product of the integers in [12733118, 12800792) mod 34614961
-- statement:
--   $$\prod_{12733118 \le x < 12800792} x \equiv 28753668 \pmod{34614961}.$$
--
--   _Role:_ piece 19 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_18 : (∏ x ∈ Ico 12733118 12800792, x) % 34614961 = 28753668 := by sorry
