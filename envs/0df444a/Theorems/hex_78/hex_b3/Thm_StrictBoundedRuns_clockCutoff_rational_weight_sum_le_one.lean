-- Prove2me | Theorems.hex_78.hex_b3.Thm_StrictBoundedRuns_clockCutoff_rational_weight_sum_le_one
-- name    : StrictBoundedRuns.clockCutoff_rational_weight_sum_le_one
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T15:35:39.931169+00:00
-- url     : https://prove2.me/theorems/78b3163c-9d07-5188-9c9b-0d28f7591b92
-- title:
--   The rational letter weights $0.6132$ and $0.3863$ sum to at most one over every clock cutoff level
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$, the predicate "$w$ is successful from $x$", the word clock $\mathrm{wordClock}(w)=\sum_{a\in w}\kappa(a)$ ($\kappa(A)=11$, $\kappa(B)=16$), $\log_2$ (`logTwo`), $\tau$, and the objects of the bundle `collatzStrictBoundedRunsEscape` (clock cutoff words $W_h$, weights $0.6132$ and $0.3863$, strict cycles, escaping starts and their count).
--
--   **Theorem.** For every $h\in\mathbb{N}$, with $W_h$ the clock cutoff words of level $h$ and $|w|_A,|w|_B$ the numbers of letters $A$ and $B$ in $w$,
--
--   $$\sum_{w\in W_h} 0.6132^{|w|_A}\,0.3863^{|w|_B}\;\le\;1.$$
--
--   Here $0.6132+0.3863\le 1$, and $W_h$ is a prefix-free cut of the binary word tree, so this is the Kraft-type inequality for that cut.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunEscape.lean, sha256 3307f8419cf58e202df655415043c5bda26ede7691917621bbbc1abf09baf89a (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem clockCutoff_rational_weight_sum_le_one.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_09.hex_68.Def_collatzStrictBoundedRunsEscape

namespace StrictBoundedRuns

theorem clockCutoff_rational_weight_sum_le_one (h : ℕ) :
    (∑ w ∈ clockCutoffWords h,
      cutoffWeightA ^ w.count Letter.A *
        cutoffWeightB ^ w.count Letter.B) ≤ 1 := by sorry

end StrictBoundedRuns
