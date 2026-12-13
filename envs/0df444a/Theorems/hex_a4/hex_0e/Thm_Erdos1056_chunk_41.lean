-- Prove2me | Theorems.hex_a4.hex_0e.Thm_Erdos1056_chunk_41
-- name    : Erdos1056.chunk_41
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:52.015957+00:00
-- url     : https://prove2.me/theorems/a40e2827-a030-5bab-9be2-1a5f415c276e
-- title:
--   Product of the integers in [33199853, 33505795) mod 34614961
-- statement:
--   $$\prod_{33199853 \le x < 33505795} x \equiv 13086214 \pmod{34614961}.$$
--
--   _Role:_ piece 42 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_41 : (∏ x ∈ Ico 33199853 33505795, x) % 34614961 = 13086214 := by sorry
