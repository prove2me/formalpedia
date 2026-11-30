-- Prove2me | Theorems.hex_b3.hex_28.Thm_Nikodym_LowerBound_lt_mul
-- name    : Nikodym.LowerBound.lt_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:02:12.531494+00:00
-- url     : https://prove2.me/theorems/b3282c79-0f58-4823-a06b-f37779a23449
-- title:
--   Lower Bound: lt mul
-- statement:
--   Blueprint C05: `a * M < r * L` for `r = a * M / L + 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L21-L24
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L21-L24

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
set_option autoImplicit true
open Nikodym Nikodym.LowerBound

theorem Nikodym.LowerBound.lt_mul (a M L : ℕ) (hL : 0 < L) :
    a * M < (a * M / L + 1) * L := by sorry
