-- Prove2me | Theorems.hex_c8.hex_4c.Thm_Waring_G_two
-- name    : Waring.G_two
-- status  : Open
-- author  : @LG
-- created : 2026-12-18T02:14:57.638665+00:00
-- url     : https://prove2.me/theorems/c84c9b4a-1302-5a25-a889-d0caf92a189f
-- title:
--   Known value — G(2) = 4
-- statement:
--   G(2)=4: every sufficiently large integer is a sum of four squares (Lagrange), and integers congruent to 7 mod 8 (arbitrarily large) require four squares, so fewer than four do not suffice. A proved classical value.
-- source:
--   https://en.wikipedia.org/wiki/Waring%27s_problem

import Mathlib
import Definitions.hex_1b.hex_59.Def_Waring_Defs

namespace Waring
theorem G_two : G 2 = 4 := by sorry
end Waring
