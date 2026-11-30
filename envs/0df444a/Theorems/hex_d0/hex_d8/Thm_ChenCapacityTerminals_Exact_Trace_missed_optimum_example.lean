-- Prove2me | Theorems.hex_d0.hex_d8.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_example
-- name    : ChenCapacityTerminals.Exact.Trace.missed_optimum_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:04:51.02663+00:00
-- url     : https://prove2.me/theorems/d0d8bfb6-0b4e-5d77-92eb-3804ffa33c6f
-- title:
--   Section 4.1 example: pairs cost $17$, $\{a_i\}$ costs $118$, $\{h\}$ costs $87+2P$, optimum $17$
-- statement:
--   These are the cut values in the Section 4.1 example "Tracing a missed optimum through the schedule". The graph is `CCT_TraceExample`: root $r$, vertex $h$, and $P$ pairs $(a_i,b_i)$, with $r\to h$ of capacity $87$, $r\to a_i$ of capacity $17$, both arcs between $a_i,b_i$ of capacity $101$, and unit arcs from every pair vertex to $h$. Write $f(X)$ for the entering capacity of a rooted sink side $X$ (a vertex set avoiding $r$). Then:
--
--   1. every whole pair $\{a_i,b_i\}$ has $f=17$;
--   2. a union of $j$ whole pairs, excluding $h$, has $f=17j$;
--   3. the singleton $\{a_i\}$ has $f=118$, the initial incumbent;
--   4. the singleton $\{h\}$ has $f=87+2P$, which is $343$ for $P=128$;
--   5. any side containing $h$ pays at least $87$;
--   6. any side splitting a pair pays at least $101$;
--   7. every nonempty rooted side has $f\ge17$, so the minimum rooted cut value is $17$, attained by each whole pair.
--
--   In the paper: "Every whole pair is an optimal sink side of value 17. Any side splitting a pair pays at least 101, a nonempty union of $j$ whole pairs excluding $h$ costs $17j$, and a side containing $h$ pays at least 87. … the singleton $\{a_1\}$ supplies an initial upper bound of 118. … Its pair cut has value 343: the singleton $\{h\}$ has this cost."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, paragraph 'Tracing a missed optimum through the schedule' (values 17, 17j, 101, 87, 118, 343).

import Definitions.hex_16.hex_3f.Def_CCT_TraceExample
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Trace

theorem missed_optimum_example (P : ℕ) :
    -- every whole pair is a sink side of value 17
    (∀ i : Fin P, enter ({.inr (i, true), .inr (i, false)} : Finset (TV P)) = 17) ∧
    -- a nonempty union of j whole pairs excluding h costs 17 j
    (∀ S : Finset (Fin P),
      enter (S.biUnion fun i => ({.inr (i, true), .inr (i, false)} : Finset (TV P))) =
        17 * S.card) ∧
    -- the singleton {a_i} supplies the initial upper bound 118
    (∀ i : Fin P, enter ({.inr (i, true)} : Finset (TV P)) = 118) ∧
    -- the singleton {h} costs 87 + 2P (343 for P = 128)
    enter ({.inl true} : Finset (TV P)) = 87 + 2 * P ∧
    -- a side containing h pays at least 87
    (∀ X : Finset (TV P), .inl false ∉ X → .inl true ∈ X → 87 ≤ enter X) ∧
    -- a side splitting a pair pays at least 101
    (∀ (X : Finset (TV P)) (i : Fin P) (x : Bool),
      .inr (i, x) ∈ X → .inr (i, !x) ∉ X → 101 ≤ enter X) ∧
    -- hence the optimum value over nonempty rooted sides is 17
    (∀ X : Finset (TV P), .inl false ∉ X → X.Nonempty → 17 ≤ enter X) := by sorry

end ChenCapacityTerminals.Exact.Trace
