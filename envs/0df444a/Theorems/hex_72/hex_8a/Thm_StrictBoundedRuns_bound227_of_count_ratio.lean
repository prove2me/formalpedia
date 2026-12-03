-- Prove2me | Theorems.hex_72.hex_8a.Thm_StrictBoundedRuns_bound227_of_count_ratio
-- name    : StrictBoundedRuns.bound227_of_count_ratio
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T05:12:04.528558+00:00
-- url     : https://prove2.me/theorems/728aa541-20ff-539c-a80d-849f99878350
-- title:
--   Word clock below $227\log_2 x$ when $181\,\#_A(w)\le 100\,\#_B(w)$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), the native start condition $x\equiv 9 \pmod{10}$, the word clock, and the letter counts of the definition bundles `collatzStrictBoundedRuns` and `collatzStrictBoundedRunsCount`.
--
--   **Theorem.** Let $w$ be a nonempty word over $\{A,B\}$ that is successful from $x\in\mathbb{N}$ (as above). If the letter counts satisfy $181\,\#_A(w)\le 100\,\#_B(w)$, then
--
--   $$\sum_i \kappa(a_i) = 11\,\#_A(w)+16\,\#_B(w) \;<\; 227\,\log_2 x .$$
--
--   It is the count-ratio counterpart of the bound for words with at most $104$ maximal $A$-runs: the hypothesis constrains the proportion of letters $A$ rather than the number of runs.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR2.lean, sha256 3c987ef63ddc373457a58d8dd92919daee2eab8f60659487d4a005a35a8268bc (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem bound227_of_count_ratio.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_0d.hex_d3.Def_collatzStrictBoundedRunsCount

namespace StrictBoundedRuns

theorem bound227_of_count_ratio {w : List Letter} {x : ℕ}
    (h : Successful w x) (hne : w ≠ [])
    (hratio : 181 * countA w ≤ 100 * countB w) :
    (wordClock w : ℝ) < 227 * logTwo (x : ℝ) := by sorry

end StrictBoundedRuns
