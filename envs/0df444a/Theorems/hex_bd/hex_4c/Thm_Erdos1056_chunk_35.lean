-- Prove2me | Theorems.hex_bd.hex_4c.Thm_Erdos1056_chunk_35
-- name    : Erdos1056.chunk_35
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:11:23.342031+00:00
-- url     : https://prove2.me/theorems/bd4cd635-492c-5714-9552-a4f0a5a03699
-- title:
--   Product of the integers in [26908397, 27956973) mod 34614961
-- statement:
--   $$\prod_{26908397 \le x < 27956973} x \equiv 18149024 \pmod{34614961}.$$
--
--   _Role:_ piece 36 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_35 : (∏ x ∈ Ico 26908397 27956973, x) % 34614961 = 18149024 := by sorry
