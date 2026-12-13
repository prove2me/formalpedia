-- Prove2me | Theorems.hex_8c.hex_b0.Thm_Erdos1056_chunk_38
-- name    : Erdos1056.chunk_38
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:51.378023+00:00
-- url     : https://prove2.me/theorems/8cb01a72-5477-54c1-96e1-590881282a53
-- title:
--   Product of the integers in [30054125, 31102701) mod 34614961
-- statement:
--   $$\prod_{30054125 \le x < 31102701} x \equiv 15294466 \pmod{34614961}.$$
--
--   _Role:_ piece 39 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_38 : (∏ x ∈ Ico 30054125 31102701, x) % 34614961 = 15294466 := by sorry
