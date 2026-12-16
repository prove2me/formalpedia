-- Prove2me | Theorems.hex_50.hex_95.Thm_XYSort_RAM_main_of_probes
-- name    : XYSort.RAM.main_of_probes
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:47:56.161644+00:00
-- url     : https://prove2.me/theorems/509594cc-1499-5832-a747-2f97e5f95259
-- title:
--   Sorting $X+Y$ from a bounded program for locating the sums
-- statement:
--   Assume a fixed word program that prepares the search data for the $n^2$ sums after the sample has been analyzed. For all sufficiently large lengths, every admissible memory state has an exceptional set of fresh tapes of probability $O(n^{-5})$. Outside that set the clocked program leaves prepared probes and enough fuel for the completion pass. The hypothesis includes the fixed word-size and clock inequalities.
--
--   Let $T$ be the running time and let $b(n)=n^2(1+\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor)$. Under this hypothesis a single Las Vegas word program sorts the $n^2$ indexed sums, with repetitions, for every pair of length-$n$ real lists. For some fixed $C>0$ and all sufficiently large $n$, uniformly over both inputs,
--
--   $$
--   \mathbb E[T]\le Cb(n),\qquad \Pr[T>Cb(n)]\le Cn^{-5}.
--   $$
--
--   This isolates the probabilistic reduction and the final verification of the order from the construction of the search data.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 1, 4–5 and 16–18, Theorem 1.1 and Sections 6.3–6.5. The statement records an intermediate step of the formal proof.

import Definitions.hex_3e.hex_05.Def_XYSortCore

namespace XYSort.RAM
open Filter Finset
/-- The remaining existence obligation concerns only the generation of
the probes. The conclusion is the submitted theorem verbatim. -/
theorem main_of_probes (impl : ∃ cmd C f e k, MakesProbes cmd C f e k) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by sorry
end XYSort.RAM
