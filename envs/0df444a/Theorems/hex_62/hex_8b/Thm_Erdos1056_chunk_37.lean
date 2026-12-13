-- Prove2me | Theorems.hex_62.hex_8b.Thm_Erdos1056_chunk_37
-- name    : Erdos1056.chunk_37
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:51.283186+00:00
-- url     : https://prove2.me/theorems/628b1ce5-a255-5458-ad00-92001d4985b4
-- title:
--   Product of the integers in [29005549, 30054125) mod 34614961
-- statement:
--   $$\prod_{29005549 \le x < 30054125} x \equiv 33759286 \pmod{34614961}.$$
--
--   _Role:_ piece 38 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_37 : (∏ x ∈ Ico 29005549 30054125, x) % 34614961 = 33759286 := by sorry
