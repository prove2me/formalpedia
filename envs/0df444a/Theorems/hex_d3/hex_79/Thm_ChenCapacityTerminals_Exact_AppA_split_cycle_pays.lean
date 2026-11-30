-- Prove2me | Theorems.hex_d3.hex_79.Thm_ChenCapacityTerminals_Exact_AppA_split_cycle_pays
-- name    : ChenCapacityTerminals.Exact.AppA.split_cycle_pays
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:32:15.196778+00:00
-- url     : https://prove2.me/theorems/d3799a1a-b12a-5000-a964-ac524149d46e
-- title:
--   Prop. A.1: a side splitting a capacity-$B$ directed cycle (a cluster or a padding pair) pays at least $B$
-- statement:
--   This formalizes the first step of the uniqueness argument in the proof of Proposition A.1 of the source: "A rooted side containing an anchor, guard or filler, or splitting a cluster or pair, pays at least $B$." The construction puts "a directed cycle of capacity $B$ per arc within each cluster", "weight $B$ in both directions within each padding pair", and "an arc of weight $B$ from $r$ to every anchor, guard and filler".
--
--   Let $G$ be a valid network, meaning every arc has endpoints in the vertex set and nonnegative capacity. Let $X$ be a vertex set and $f(X)$ the total capacity of the arcs entering $X$ from $V\setminus X$. Then:
--   1. every arc $u\to v$ with $u\notin X$ and $v\in X$ satisfies $c(u\to v)\le f(X)$;
--   2. let $c_0\to c_1\to\cdots\to c_{p-1}\to c_0$ be a directed cycle of arcs of capacity $B$, with indices taken modulo $p$. If $X$ contains some $c_j$ but not some $c_i$, then
--   $$
--   f(X)\ \ge\ B .
--   $$
--
--   In Proposition A.1, item 2 applies to the cluster cycles and, with $p=2$, to the two opposite arcs of a padding pair. Item 1 applies to the arc $r\to v$ of weight $B$ for an anchor, guard or filler $v\in X$ of a rooted side. Since $B=10\lambda$, none of these sides is a minimum.
--
--   **Formalization Note.** The cut is the mission's `cut G X`, the sum over arc records with tail in `G.vertices \ X` and head in `X`. The cycle is given by a labelling $c:\mathbb N\to\mathbb N$ and the arc records `⟨c i, c ((i + 1) % p), B⟩`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1, construction (p. 13: 'Put a directed cycle of capacity B per arc within each cluster, put weight B in both directions within each padding pair, and add an arc of weight B from r to every anchor, guard and filler') and 'Unique optimum' (p. 13: 'A rooted side containing an anchor, guard or filler, or splitting a cluster or pair, pays at least B').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.AppA

theorem split_cycle_pays (G : Network) (hG : G.Valid) (X : Finset ℕ) :
    -- an arc record entering X from outside contributes its whole capacity to the cut ...
    (∀ e ∈ G.arcs, e.tail ∉ X → e.head ∈ X → e.capacity ≤ cut G X) ∧
    -- ... so if a directed cycle c 0 → c 1 → ⋯ → c (p-1) → c 0 of arcs of capacity B
    -- has a vertex inside X and a vertex outside X, then X pays at least B
    (∀ (p : ℕ) (c : ℕ → ℕ) (B : ℝ),
      (∀ i < p, (⟨c i, c ((i + 1) % p), B⟩ : Arc) ∈ G.arcs) →
      (∃ i < p, c i ∉ X) → (∃ j < p, c j ∈ X) → B ≤ cut G X) := by sorry

end ChenCapacityTerminals.Exact.AppA
