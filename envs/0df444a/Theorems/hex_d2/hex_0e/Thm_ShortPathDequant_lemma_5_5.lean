-- Prove2me | Theorems.hex_d2.hex_0e.Thm_ShortPathDequant_lemma_5_5
-- name    : ShortPathDequant.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:15.533585+00:00
-- url     : https://prove2.me/theorems/d20e1e08-0f10-5ca6-8d8d-f8eb171f3654
-- title:
--   Entropy lower bound for a layer: $\binom Nr\ge2^{Nh(r/N)}/(N+1)$
-- statement:
--   For integers $N\ge1$ and $0\le r\le N$,
--   $$\binom Nr\ \ge\ \frac1{N+1}\,2^{Nh(r/N)}.$$
--
--   This standard bound (see Mitzenmacher and Upfal, Lemma 10.2) gives the lower bound on the size of the successful restricted ball.
--
--   Differences from the source: none.
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Lemma 5.5, p. 26 (PDF 28)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Lemma 5.5** (Entropy lower bound for a layer), arXiv:2604.12131v1, p. 26 (PDF 28):
for integers `N ≥ 1` and `0 ≤ r ≤ N`, `C(N, r) ≥ 2^{N h(r/N)} / (N + 1)`. -/
theorem lemma_5_5 (N r : ℕ) (hN : 1 ≤ N) (hr : r ≤ N) :
    (2 : ℝ) ^ (N * h (r / N)) / (N + 1) ≤ (N.choose r : ℝ) := by sorry

end ShortPathDequant
