-- Prove2me | Theorems.hex_72.hex_20.Thm_Erdos1056_chunk_40
-- name    : Erdos1056.chunk_40
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:51.829571+00:00
-- url     : https://prove2.me/theorems/72208b14-6630-5769-b8c8-5c74cc155221
-- title:
--   Product of the integers in [32151277, 33199853) mod 34614961
-- statement:
--   $$\prod_{32151277 \le x < 33199853} x \equiv 23426270 \pmod{34614961}.$$
--
--   _Role:_ piece 41 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_40 : (∏ x ∈ Ico 32151277 33199853, x) % 34614961 = 23426270 := by sorry
