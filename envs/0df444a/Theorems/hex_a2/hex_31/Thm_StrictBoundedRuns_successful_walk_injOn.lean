-- Prove2me | Theorems.hex_a2.hex_31.Thm_StrictBoundedRuns_successful_walk_injOn
-- name    : StrictBoundedRuns.successful_walk_injOn
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T13:44:31.510753+00:00
-- url     : https://prove2.me/theorems/a231feda-a93b-5773-b8f8-008a54877dab
-- title:
--   The composite map of a word is injective on the starts from which it is successful
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds), and the word clock $\mathrm{wordClock}(w)=\sum_{a\in w}\kappa(a)$ with $\kappa(A)=11$, $\kappa(B)=16$, all from the definition bundle `collatzStrictBoundedRuns`.
--
--   **Theorem.** For every word $w$, the map $x\mapsto \mathrm{walk}(w,x)$ is injective on $\{x\in\mathbb{N} : w \text{ is successful from } x\}$: if $w$ is successful from $x$ and from $y$ and $\mathrm{walk}(w,x)=\mathrm{walk}(w,y)$, then $x=y$.
--
--   Guarded steps have unique guarded predecessors, so a successful itinerary can be run backwards from its endpoint.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunCyl.lean, sha256 22af8a25a8d4772f91d85d3b4718612f8edc84beb8e62e8e548c7c7b89bbb321 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem successful_walk_injOn.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_d4.hex_84.Def_collatzStrictBoundedRuns

namespace StrictBoundedRuns

theorem successful_walk_injOn (w : List Letter) :
    Set.InjOn (walk w) {x : ℕ | Successful w x} := by sorry

end StrictBoundedRuns
