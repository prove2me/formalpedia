-- Prove2me | Theorems.hex_5f.hex_13.Thm_Dangalchev2026_thm9
-- name    : Dangalchev2026.thm9
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:37:10.065229+00:00
-- url     : https://prove2.me/theorems/5f1313f5-f786-5a4b-879c-60bb18b181e0
-- title:
--   Theorem 9: closeness of $P_n\bar P_n$ ($n\ge5$)
-- statement:
--   $C(P_n\bar P_n)=(9n^2+3n-6)/8$ for $n\ge5$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 9 (the cases $n=3,4$ are separate items)

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm9 (n : ℕ) (hn : 5 ≤ n) :
    closeness (compPrism (pathGraph n)) = (9 * (n : ℚ) ^ 2 + 3 * n - 6) / 8 := by sorry

end Dangalchev2026
