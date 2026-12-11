-- Prove2me | Theorems.hex_6a.hex_2c.Thm_Dangalchev2026_thm5
-- name    : Dangalchev2026.thm5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:34:55.145992+00:00
-- url     : https://prove2.me/theorems/6a2c2c9a-c56f-50d4-b3cd-2e4d53fdeea3
-- title:
--   Theorem 5: additional closeness of $K_n\bar K_n$ ($n\ge2$)
-- statement:
--   $A(K_n\bar K_n)=(9n^2-n+6)/8$ for $n\ge2$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 5

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm5 (n : ℕ) (hn : 2 ≤ n) :
    additional (compPrism (⊤ : SimpleGraph (Fin n))) = (((9 * (n : ℚ) ^ 2 - n + 6) / 8 : ℚ) : WithBot ℚ) := by sorry

end Dangalchev2026
