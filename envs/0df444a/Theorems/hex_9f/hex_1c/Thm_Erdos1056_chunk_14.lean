-- Prove2me | Theorems.hex_9f.hex_1c.Thm_Erdos1056_chunk_14
-- name    : Erdos1056.chunk_14
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:33.221551+00:00
-- url     : https://prove2.me/theorems/9f1c7a48-321b-5273-afb5-8f4f32ff1a1d
-- title:
--   Product of the integers in [9961408, 11009984) mod 34614961
-- statement:
--   $$\prod_{9961408 \le x < 11009984} x \equiv 31050915 \pmod{34614961}.$$
--
--   _Role:_ piece 15 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_14 : (∏ x ∈ Ico 9961408 11009984, x) % 34614961 = 31050915 := by sorry
