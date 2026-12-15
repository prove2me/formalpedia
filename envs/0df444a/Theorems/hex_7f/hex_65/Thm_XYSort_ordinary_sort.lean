-- Prove2me | Theorems.hex_7f.hex_65.Thm_XYSort_ordinary_sort
-- name    : XYSort.ordinary_sort
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T22:14:09.345597+00:00
-- url     : https://prove2.me/theorems/7f651f79-7c5d-5d22-9827-72e4ddb8dbe6
-- title:
--   Ordinary comparison sorting for the $X+Y$ fallback on the word RAM
-- statement:
--   There is a fixed finite program on the mission's word RAM that sorts all $n^2$ entries of $X+Y$, including repetitions. For every pair of lists, the expected time is at most
--   $$T(n)=422n^2(\lfloor\log_2 n\rfloor+1)+1,$$
--   and the probability of still running at time $T(n)$ is zero. At $n=0$ take $T(0)=1$. This is the slower fallback used in Section 6.5. The faster bound of Theorem 1.1 is a separate goal.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 1 and 18, introduction and Section 6.5, the fallback to ordinary comparison sorting. The explicit constant is for this implementation.

import Definitions.hex_97.hex_87.Def_XYRuntime
open XYSort

theorem XYSort.ordinary_sort : ∃ P : Program, lasVegas P ∧ ∀ (n : ℕ) (X Y : Fin n → ℝ),
    meanAtMost P X Y (422*(n^2*(Nat.log 2 n+1))+1) ∧
    tailProb P X Y (422*(n^2*(Nat.log 2 n+1))+1) = 0 := by sorry
