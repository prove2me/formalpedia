-- Prove2me | Theorems.hex_8e.hex_d7.Thm_StrictBoundedRuns_successful_fixed_length_fiber_card_le_one
-- name    : StrictBoundedRuns.successful_fixed_length_fiber_card_le_one
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T13:44:32.252497+00:00
-- url     : https://prove2.me/theorems/8ed71a3a-befa-5bd7-b7d4-baec64292f59
-- title:
--   At most one start reaches a given endpoint by a successful word of a given length
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds), and the word clock $\mathrm{wordClock}(w)=\sum_{a\in w}\kappa(a)$ with $\kappa(A)=11$, $\kappa(B)=16$, all from the definition bundle `collatzStrictBoundedRuns`.
--
--   **Theorem.** Let $n,z\in\mathbb{N}$ and let $s$ be a finite set of natural numbers such that for every $x\in s$ there is a word $w$ of length $n$ that is successful from $x$ with $\mathrm{walk}(w,x)=z$. Then
--
--   $$|s|\le 1.$$
--
--   Equivalently, a successful word of fixed length ending at $z$ determines both the word and its start: backward successful itineraries do not branch.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunCyl.lean, sha256 22af8a25a8d4772f91d85d3b4718612f8edc84beb8e62e8e548c7c7b89bbb321 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem successful_fixed_length_fiber_card_le_one.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_d4.hex_84.Def_collatzStrictBoundedRuns

namespace StrictBoundedRuns

theorem successful_fixed_length_fiber_card_le_one
    {n z : ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, ∃ w : List Letter,
      w.length = n ∧ Successful w x ∧ walk w x = z) :
    s.card ≤ 1 := by sorry

end StrictBoundedRuns
