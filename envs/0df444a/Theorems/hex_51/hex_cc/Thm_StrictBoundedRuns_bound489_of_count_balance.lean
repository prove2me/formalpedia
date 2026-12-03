-- Prove2me | Theorems.hex_51.hex_cc.Thm_StrictBoundedRuns_bound489_of_count_balance
-- name    : StrictBoundedRuns.bound489_of_count_balance
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T05:12:04.950154+00:00
-- url     : https://prove2.me/theorems/51ccb0ca-8dce-514f-9018-651d060fa1f0
-- title:
--   Word clock below $489\log_2 x$ when $\#_A(w)\le \#_B(w)+1$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), the native start condition $x\equiv 9 \pmod{10}$, the word clock, and the letter counts of the definition bundles `collatzStrictBoundedRuns` and `collatzStrictBoundedRunsCount`.
--
--   **Theorem.** Let $w$ be a nonempty word over $\{A,B\}$ that is successful from $x\in\mathbb{N}$: $x\equiv 9 \pmod{10}$ and every letter is guarded at the value reached before it. If $w$ contains at most one more letter $A$ than letters $B$, $\#_A(w)\le \#_B(w)+1$, then
--
--   $$\sum_i \kappa(a_i) = 11\,\#_A(w)+16\,\#_B(w) \;<\; 489\,\log_2 x .$$
--
--   No bound on the number or length of the runs of $A$ is assumed; only the balance between the two letter counts.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR2.lean, sha256 3c987ef63ddc373457a58d8dd92919daee2eab8f60659487d4a005a35a8268bc (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem bound489_of_count_balance.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_0d.hex_d3.Def_collatzStrictBoundedRunsCount

namespace StrictBoundedRuns

theorem bound489_of_count_balance {w : List Letter} {x : ℕ}
    (h : Successful w x) (hne : w ≠ [])
    (hbalance : countA w ≤ countB w + 1) :
    (wordClock w : ℝ) < 489 * logTwo (x : ℝ) := by sorry

end StrictBoundedRuns
