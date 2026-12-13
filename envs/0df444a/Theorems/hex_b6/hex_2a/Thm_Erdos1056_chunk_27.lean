-- Prove2me | Theorems.hex_b6.hex_2a.Thm_Erdos1056_chunk_27
-- name    : Erdos1056.chunk_27
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:44.848305+00:00
-- url     : https://prove2.me/theorems/b62a4bac-edc4-551c-80b3-a0cdd57d15cd
-- title:
--   Product of the integers in [19897412, 19969552) mod 34614961
-- statement:
--   $$\prod_{19897412 \le x < 19969552} x \equiv 1 \pmod{34614961}.$$
--
--   _Role:_ piece 28 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_27 : (∏ x ∈ Ico 19897412 19969552, x) % 34614961 = 1 := by sorry
