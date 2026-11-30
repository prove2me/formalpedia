-- Prove2me | Theorems.hex_6c.hex_15.Thm_ChenCapacityTerminals_Exact_Trace_side_costs_network
-- name    : ChenCapacityTerminals.Exact.Trace.side_costs_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:28.404251+00:00
-- url     : https://prove2.me/theorems/6c15d3c3-f9c6-5d31-8064-434a8c7204c5
-- title:
--   Trace example on networks: unions of $j$ pairs cost $17j$, sides with $h$ pay $\ge87$, split pairs pay $\ge101$
-- statement:
--   This is the cost analysis of the Section 4.1 trace example of the source, stated on the mission's network type: "Every whole pair is an optimal sink side of value 17. Any side splitting a pair pays at least 101, a nonempty union of $j$ whole pairs excluding $h$ costs $17j$, and a side containing $h$ pays at least 87."
--
--   Let $G$ be the trace network with $P$ pairs: root $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - both arcs between $a_i$ and $b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Let $f$ be its cut function. Then:
--   1. for every set $S$ of pair indices,
--   $$
--   f\Bigl(\bigcup_{i\in S}\{a_i,b_i\}\Bigr)=17\,|S| ;
--   $$
--   2. every vertex set $X$ with $h\in X$ and $r\notin X$ has $f(X)\ge87$;
--   3. every vertex set $X$ that splits some pair (contains exactly one of $a_i,b_i$) has $f(X)\ge101$.
--
--   **Formalization Note.** $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`. Item 3 needs no assumption on the root.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, 'Tracing a missed optimum through the schedule' (p. 10): 'Any side splitting a pair pays at least 101, a nonempty union of j whole pairs excluding h costs 17j, and a side containing h pays at least 87.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem side_costs_network (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- a union of j whole pairs (excluding h) costs 17 j ...
    (∀ S : Finset (Fin P),
      cut G (S.biUnion fun i => ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ)) = 17 * S.card) ∧
    -- ... a side containing h (and not r) pays at least 87 ...
    (∀ X ⊆ G.vertices, 0 ∉ X → 1 ∈ X → 87 ≤ cut G X) ∧
    -- ... and any side splitting a pair pays at least 101
    (∀ X ⊆ G.vertices, ∀ i : Fin P,
      ((2 + 2 * (i : ℕ) ∈ X ∧ 3 + 2 * (i : ℕ) ∉ X) ∨ (3 + 2 * (i : ℕ) ∈ X ∧ 2 + 2 * (i : ℕ) ∉ X)) →
        101 ≤ cut G X) := by sorry

end ChenCapacityTerminals.Exact.Trace
