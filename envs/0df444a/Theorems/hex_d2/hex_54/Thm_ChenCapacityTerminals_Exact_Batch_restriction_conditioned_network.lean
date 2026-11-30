-- Prove2me | Theorems.hex_d2.hex_54.Thm_ChenCapacityTerminals_Exact_Batch_restriction_conditioned_network
-- name    : ChenCapacityTerminals.Exact.Batch.restriction_conditioned_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:06:53.62143+00:00
-- url     : https://prove2.me/theorems/d2546c65-e913-553f-8a53-b9a25ca0328a
-- title:
--   Section 3 restriction: $D|C$ keeps cuts, inherits (3) at rate $\eta$, and has size $\le 1+b(C)$
-- statement:
--   This is the restriction paragraph of Section 3 on the mission's networks: "For a region $C$ of nonroots, let $D|C$ be the graph obtained by identifying its exterior to $q$ and dropping all loops and arcs into $q$. A subset of $C$ has exactly its old entering capacity. Its new indegree cannot exceed its old indegree when parallel arcs are coalesced. Consequently $D|C$ has size at most $1+b(C)$, counting vertices and arcs, and inherits (3)."
--
--   Let $D$ be a valid directed network on $V$ with root $q$. Let $C\subseteq V$ be a region of nonroots, and let the masses satisfy $b(v)\ge1+\deg^-(v)$ on $C$. Suppose $D$ is conditioned at rate $\eta$:
--   $$f_D(X)\ \ge\ \eta\,b(X)\qquad(X\subseteq V\setminus\{q\}).\tag{3}$$
--   Let $D|C$ be the restriction: keep the arcs with heads in $C$ and redirect their outside tails to $q$. Then:
--   1. every $X\subseteq C$ has the same entering capacity in $D|C$ as in $D$;
--   2. $D|C$ is conditioned at the same rate $\eta$ for the surviving masses;
--   3. $D|C$ has size (vertices plus arc records) at most $1+b(C)$.
--
--   **Formalization Note.** Conditioning is the mission predicate `Conditioned`, the size is `Network.size`, and $\deg^-$ is `indegree`. The restriction is written explicitly on `insert q C`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, paragraph before Lemma 3.1: 'Consequently D|C has size at most 1+b(C), counting vertices and arcs, and inherits (3).'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem restriction_conditioned_network (G : Network) (hV : G.Valid) (q : ℕ) (C : Finset ℕ) (hqC : q ∉ C)
    (hCV : C ⊆ G.vertices) (b : ℕ → ℕ) (hb : ∀ v ∈ C, 1 + indegree G v ≤ b v) (η : ℝ)
    (hcond : Conditioned G q b η) :
    -- the restriction D|C: arcs with heads in C, external tails redirected to the root q
    let R : Network := ⟨insert q C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else q, e.head, e.capacity⟩)⟩
    -- every subset of C keeps its entering capacity ...
    (∀ X ⊆ C, cut R X = cut G X) ∧
    -- ... D|C inherits (3) at the same rate ...
    Conditioned R q b η ∧
    -- ... and has size at most 1 + b(C)
    R.size ≤ 1 + mass b C := by sorry

end ChenCapacityTerminals.Exact.Batch
