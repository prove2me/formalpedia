-- Prove2me | Theorems.hex_7b.hex_57.Thm_Miyadera2026_example_6_3
-- name    : Miyadera2026.example_6_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:33:31.637931+00:00
-- url     : https://prove2.me/theorems/7b579a34-9918-52c5-8812-7750be0ed913
-- title:
--   Example 6.3: H for n = 11
-- statement:
--   For $n=11$ and questions $i=0,\dots,5$, the nonzero coefficients $h_0,h_2,h_4$ of $H_i$ with nonnegative index are $(52,23,1)$, $(22,11,1)$, $(-10,-7,-1)$, $(22,13,1)$, $(16,7,1)$, $(4,1,-1)$, and $h_k=0$ for every other $k\ge0$. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Example 6.3

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem example_6_3 (i : Fin 6) (h : ℤ → ℤ) (hh : IsH 11 (Fin.castLE (by norm_num) i) h) :
    ![h 0, h 2, h 4] =
      (![![52, 23, 1], ![22, 11, 1], ![-10, -7, -1], ![22, 13, 1], ![16, 7, 1], ![4, 1, -1]] i) ∧
    ∀ k : ℤ, 0 ≤ k → k ≠ 0 → k ≠ 2 → k ≠ 4 → h k = 0 := by sorry

end Miyadera2026
