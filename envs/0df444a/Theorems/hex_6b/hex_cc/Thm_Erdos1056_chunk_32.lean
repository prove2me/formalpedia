-- Prove2me | Theorems.hex_6b.hex_cc.Thm_Erdos1056_chunk_32
-- name    : Erdos1056.chunk_32
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:46.25914+00:00
-- url     : https://prove2.me/theorems/6bcc96d0-7c20-55c8-a48d-d14293d44948
-- title:
--   Product of the integers in [23762669, 24811245) mod 34614961
-- statement:
--   $$\prod_{23762669 \le x < 24811245} x \equiv 31181051 \pmod{34614961}.$$
--
--   _Role:_ piece 33 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_32 : (∏ x ∈ Ico 23762669 24811245, x) % 34614961 = 31181051 := by sorry
