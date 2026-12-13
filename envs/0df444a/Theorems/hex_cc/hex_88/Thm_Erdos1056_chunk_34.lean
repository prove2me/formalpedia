-- Prove2me | Theorems.hex_cc.hex_88.Thm_Erdos1056_chunk_34
-- name    : Erdos1056.chunk_34
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:51.564346+00:00
-- url     : https://prove2.me/theorems/cc883012-820d-532f-961c-cbb2b451cc89
-- title:
--   Product of the integers in [25859821, 26908397) mod 34614961
-- statement:
--   $$\prod_{25859821 \le x < 26908397} x \equiv 29451410 \pmod{34614961}.$$
--
--   _Role:_ piece 35 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_34 : (∏ x ∈ Ico 25859821 26908397, x) % 34614961 = 29451410 := by sorry
