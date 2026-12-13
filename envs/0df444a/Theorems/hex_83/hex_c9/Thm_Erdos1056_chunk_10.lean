-- Prove2me | Theorems.hex_83.hex_c9.Thm_Erdos1056_chunk_10
-- name    : Erdos1056.chunk_10
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:32.824366+00:00
-- url     : https://prove2.me/theorems/83c9b551-acaa-5ff3-8569-10a9a765572f
-- title:
--   Product of the integers in [5767104, 6815680) mod 34614961
-- statement:
--   $$\prod_{5767104 \le x < 6815680} x \equiv 3698276 \pmod{34614961}.$$
--
--   _Role:_ piece 11 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_10 : (∏ x ∈ Ico 5767104 6815680, x) % 34614961 = 3698276 := by sorry
