-- Prove2me | Theorems.hex_71.hex_a7.Thm_Nikodym_LowerBound_le_mul_add
-- name    : Nikodym.LowerBound.le_mul_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:41:50.796776+00:00
-- url     : https://prove2.me/theorems/71a72212-8461-520f-8748-c014d8cea52c
-- title:
--   Lower Bound: le mul add
-- statement:
--   Blueprint C05: `a * M + L ≤ (a + 1) * M` when `L ≤ M`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L33-L36
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L33-L36

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
set_option autoImplicit true
open Nikodym Nikodym.LowerBound

theorem Nikodym.LowerBound.le_mul_add (a M L : ℕ) (hLM : L ≤ M) :
    a * M + L ≤ (a + 1) * M := by sorry
