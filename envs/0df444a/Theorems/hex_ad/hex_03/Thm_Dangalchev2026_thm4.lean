-- Prove2me | Theorems.hex_ad.hex_03.Thm_Dangalchev2026_thm4
-- name    : Dangalchev2026.thm4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:24:05.953214+00:00
-- url     : https://prove2.me/theorems/ad034740-4bc0-5dda-ba3a-19d8198fb9a4
-- title:
--   Theorem 4: residual closeness of $K_n\bar K_n$ ($n\ge3$)
-- statement:
--   $R(K_n\bar K_n)=(9n^2-7n-2)/8$ for $n\ge3$.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Theorem 4 (the paper states no lower bound on $n$)

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026

open SimpleGraph in
theorem thm4 (n : ℕ) (hn : 3 ≤ n) :
    residual (compPrism (⊤ : SimpleGraph (Fin n))) = (((9 * (n : ℚ) ^ 2 - 7 * n - 2) / 8 : ℚ) : WithTop ℚ) := by sorry

end Dangalchev2026
