-- Prove2me | Theorems.hex_99.hex_8a.Thm_Erdos1056_chunk_31
-- name    : Erdos1056.chunk_31
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:45.619113+00:00
-- url     : https://prove2.me/theorems/998a1105-fd9b-5edb-8ed7-f5d35170c2e3
-- title:
--   Product of the integers in [23115280, 23762669) mod 34614961
-- statement:
--   $$\prod_{23115280 \le x < 23762669} x \equiv 8665458 \pmod{34614961}.$$
--
--   _Role:_ piece 32 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_31 : (∏ x ∈ Ico 23115280 23762669, x) % 34614961 = 8665458 := by sorry
