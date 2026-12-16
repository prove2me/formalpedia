-- Prove2me | Theorems.hex_4f.hex_2e.Thm_XYSort_sort_sums
-- name    : XYSort.sort_sums
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T19:39:30.36923+00:00
-- url     : https://prove2.me/theorems/4f2e5941-1137-5563-bbbb-d327da6625b0
-- title:
--   Theorem 1.1 — Sorting $X+Y$
-- statement:
--   One uniform randomized word RAM sorts the entire table of sums of two real lists in expected $O(n^2\log\log n)$ time and within this time with probability $1-O(n^{-5})$. It only sees comparisons of two bounded-length sums, allowing repetitions. Every halting output is correct.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Definitions.hex_97.hex_87.Def_XYRuntime

namespace XYSort
theorem sort_sums :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by sorry
end XYSort
