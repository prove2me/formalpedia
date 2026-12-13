-- Prove2me | Theorems.hex_d1.hex_90.Thm_Erdos1056_chunk_24
-- name    : Erdos1056.chunk_24
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:40.145867+00:00
-- url     : https://prove2.me/theorems/d19081e9-2c36-50be-81b7-5e80d257151c
-- title:
--   Product of the integers in [18043672, 18784811) mod 34614961
-- statement:
--   $$\prod_{18043672 \le x < 18784811} x \equiv 16881527 \pmod{34614961}.$$
--
--   _Role:_ piece 25 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_24 : (∏ x ∈ Ico 18043672 18784811, x) % 34614961 = 16881527 := by sorry
