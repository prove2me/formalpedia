-- Prove2me | Theorems.hex_86.hex_c3.Thm_StrictBoundedRuns_existsUnique_successful_clockCutoff
-- name    : StrictBoundedRuns.existsUnique_successful_clockCutoff
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T15:35:46.955155+00:00
-- url     : https://prove2.me/theorems/86c3335a-90ec-5a53-899c-31d1be40e9ae
-- title:
--   A successful word reaching clock $h$ has a unique successful cutoff word at level $h$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$, the predicate "$w$ is successful from $x$", the word clock $\mathrm{wordClock}(w)=\sum_{a\in w}\kappa(a)$ ($\kappa(A)=11$, $\kappa(B)=16$), $\log_2$ (`logTwo`), $\tau$, and the objects of the bundle `collatzStrictBoundedRunsEscape` (clock cutoff words $W_h$, weights $0.6132$ and $0.3863$, strict cycles, escaping starts and their count).
--
--   **Theorem.** Let $h,x\in\mathbb{N}$ and suppose some word $v$ is successful from $x$ with $\mathrm{wordClock}(v)\ge h$. Then there is exactly one word $w\in W_h$ that is successful from $x$.
--
--   The clock cutoff words $W_h$ thus partition the starts that reach clock $h$, which is what lets the escaping count be bounded by a weighted sum over $W_h$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunEscape.lean, sha256 3307f8419cf58e202df655415043c5bda26ede7691917621bbbc1abf09baf89a (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem existsUnique_successful_clockCutoff.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_09.hex_68.Def_collatzStrictBoundedRunsEscape

namespace StrictBoundedRuns

theorem existsUnique_successful_clockCutoff
    {h x : ℕ}
    (hex : ∃ w : List Letter, Successful w x ∧ h ≤ wordClock w) :
    ∃! w : List Letter, w ∈ clockCutoffWords h ∧ Successful w x := by sorry

end StrictBoundedRuns
