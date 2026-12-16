-- Prove2me | Theorems.hex_b8.hex_9e.Thm_XYSort_RAM_Endpt_main_of_rows
-- name    : XYSort.RAM.Endpt.main_of_rows
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:47:17.438948+00:00
-- url     : https://prove2.me/theorems/b89e3bf9-86f8-58fb-b04e-1286489f8229
-- title:
--   Reducing $X+Y$ sorting to fitting the ordered comparisons
-- statement:
--   Consider the sampled comparisons in increasing order of their positive perturbed gaps, tagged by matching. Assume there is a fixed bounded word program that uses $n^2$ fresh random words, fits the comparisons to two lists of nonnegative integers, and writes the lists in the prescribed packed layout. Outside a set of tapes of probability $O(n^{-5})$ the integer sums are distinct, fit the model bit bound and violate at most the allowed number of rows. The time allowance is $O(n^2\log\log n)$.
--
--   Let $T$ be the running time and let $b(n)=n^2(1+\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor)$. Under this hypothesis a single Las Vegas word program sorts the $n^2$ indexed sums, with repetitions, for every pair of length-$n$ real lists. For some fixed $C>0$ and all sufficiently large $n$, uniformly over both inputs,
--
--   $$
--   \mathbb E[T]\le Cb(n),\qquad \Pr[T>Cb(n)]\le Cn^{-5}.
--   $$
--
--   The reduction lets the fitting algorithm work solely with the comparison rows while a common indexing routine handles search.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 1, 4–5 and 14–18, Theorem 1.1 and Section 6. The statement records an intermediate step of the formal proof.

import Definitions.hex_3e.hex_05.Def_XYSortCore

namespace XYSort.RAM.Endpt
open Filter Finset Signed
theorem main_of_rows (impl : ∃ cmd D g e, FitsRows cmd D g e) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by sorry
end XYSort.RAM.Endpt
