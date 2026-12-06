-- Prove2me | Theorems.hex_4d.hex_ad.Thm_PvsNP_RankedReachability_reaches_by_ranked_chunks
-- name    : PvsNP.RankedReachability.reaches_by_ranked_chunks
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T05:29:00.829487+00:00
-- url     : https://prove2.me/theorems/4dad3aaf-5c9a-5234-b13a-49349ddb2141
-- title:
--   A decreasing rank bounds the time to a designated event across checked chunks
-- statement:
--   Consider a deterministic transition function, a target event predicate, a proposed invariant and a natural-number rank on states. The start state satisfies the invariant and has rank at most $T$. At every invariant state, assume there is a positive chunk length $d$ no greater than the rank. Either the event holds at a tick of that chunk before its end, or the exact state after $d$ transitions satisfies the invariant and its rank plus $d$ is at most the starting rank. Then the actual run has the event at some tick strictly before $T$. The event check can use any sound method for establishing the exact effect of a chunk.
-- source:
--   A bounded-event variant of ranking with an invariant. Related ordinary ranking techniques: Bradley, Manna and Sipma, Linear Ranking with Reachability, https://theory.stanford.edu/~arbrad/papers/lr.pdf .

import Mathlib

set_option autoImplicit false

theorem PvsNP.RankedReachability.reaches_by_ranked_chunks {S : Type*} (step : S → S) (emits : S → Prop)
    (invariant : S → Prop) (rank : S → ℕ) (start : S) (T : ℕ)
    (initial : invariant start) (budget : rank start ≤ T)
    (progress : ∀ s, invariant s →
      ∃ d : ℕ, 0 < d ∧ d ≤ rank s ∧
        ((∃ t < d, emits ((step^[t]) s)) ∨
         (invariant ((step^[d]) s) ∧ d + rank ((step^[d]) s) ≤ rank s))) :
    ∃ t < T, emits ((step^[t]) start) := by sorry
