-- Prove2me | Theorems.hex_94.hex_a8.Thm_Erdos1056_chunk_29
-- name    : Erdos1056.chunk_29
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:45.200469+00:00
-- url     : https://prove2.me/theorems/94a8ba91-6b5c-5bd3-ac14-0d0529a1479a
-- title:
--   Product of the integers in [21018128, 22066704) mod 34614961
-- statement:
--   $$\prod_{21018128 \le x < 22066704} x \equiv 22747593 \pmod{34614961}.$$
--
--   _Role:_ piece 30 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_29 : (∏ x ∈ Ico 21018128 22066704, x) % 34614961 = 22747593 := by sorry
