-- Prove2me | Theorems.hex_64.hex_57.Thm_Nikodym_LowerBound_le_r
-- name    : Nikodym.LowerBound.le_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:42:28.541325+00:00
-- url     : https://prove2.me/theorems/64570115-0d2d-58e6-ba51-b9311e4e6ca1
-- title:
--   Lower Bound: le r
-- statement:
--   Blueprint C05: `a ≤ r` for `r = a * M / L + 1`, using `0 < L` and `L ≤ M`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L39-L43
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L39-L43

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
set_option autoImplicit true
open Nikodym Nikodym.LowerBound

theorem Nikodym.LowerBound.le_r (a M L : ℕ) (hL : 0 < L) (hLM : L ≤ M) :
    a ≤ a * M / L + 1 := by sorry
