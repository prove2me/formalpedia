-- Prove2me | Theorems.hex_85.hex_04.Thm_StrictCommutator_adjacent_swap_obstruction
-- name    : StrictCommutator.adjacent_swap_obstruction
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T21:49:06.626942+00:00
-- url     : https://prove2.me/theorems/85046e11-bb95-5666-8024-bdf9171dcc88
-- title:
--   One adjacent letter swap cannot relate two strict frozen-gap identity laps
-- statement:
--   Let $m$ be coprime to $6$ and let $U,V$ be words. If the laps of both $U\,12\,V$ and $U\,21\,V$ (one adjacent swap of the two letters) are the identity modulo $m$, then $m$ divides $35$. In particular no strict cycle has two rotations differing by one adjacent letter swap.
-- source:
--   Strict frozen-gap Collatz cycles: rotation-exchange commutator obstruction (collatz-frontier, 2026).

import Mathlib
import Definitions.hex_a6.hex_63.Def_FrozenGapCommutator

namespace StrictCommutator
theorem adjacent_swap_obstruction {m : ℕ} (hm : Nat.Coprime m 6) (u v : Word)
    (h12 : LapIdentityMod m (u ++ [false, true] ++ v))
    (h21 : LapIdentityMod m (u ++ [true, false] ++ v)) :
    m ∣ 35 := by sorry
end StrictCommutator
