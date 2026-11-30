-- Prove2me | Theorems.hex_6d.hex_86.Thm_ChenCapacityTerminals_Exact_Oracle_one_oracle_call_per_block
-- name    : ChenCapacityTerminals.Exact.Oracle.one_oracle_call_per_block
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:34:29.705134+00:00
-- url     : https://prove2.me/theorems/6d86c9d0-7bf3-5513-bd83-713e4dc71727
-- title:
--   One exact oracle call on the joint network answers every query of a block
-- statement:
--   This is the "one oracle call per block" step of the resource bound in Section 4 of the source: "Give its networks disjoint copies of all vertices and arcs, then identify only their sources with one another and their sinks with one another. ... Consequently every minimum-cut partition projects to an individual minimum cut in every component, including tied components. A maximum-flow oracle returning a flow yields such a partition by residual reachability."
--
--   Let $O$ be a lawful exact oracle, and let $s\ne t$. Let $G_1,\dots,G_k$ be valid directed networks that each contain $s$ and $t$, and whose vertex sets pairwise meet exactly in $\{s,t\}$. Let $U$ be their joint network: vertex set $\{s,t\}\cup\bigcup_iV(G_i)$, with the concatenated arc lists. Then:
--   1. $(U,s,t)$ is a valid fixed-pair query;
--   2. if $X$ is the shore returned by $O$ on $(U,s,t)$, then for every $i$ the projection $X\cap V(G_i)$ is a minimum $s$-$t$ sink side of $G_i$.
--
--   So a single exact flow call on the joint network answers every query of a block simultaneously, including components whose minimum is tied.
--
--   **Formalization Note.** $U$ is the right fold of the components over the base network $(\{s,t\},\emptyset)$, lawfulness is `LawfulExactOracle`, and optimality is `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, resource-bound paragraph: 'every minimum-cut partition projects to an individual minimum cut in every component, including tied components. A maximum-flow oracle returning a flow yields such a partition by residual reachability.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem one_oracle_call_per_block (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (s t : ℕ) (hst : s ≠ t) (Gs : List Network)
    (hV : ∀ G ∈ Gs, G.Valid)
    (hmem : ∀ G ∈ Gs, s ∈ G.vertices ∧ t ∈ G.vertices)
    (hdisj : Gs.Pairwise fun G G' => G.vertices ∩ G'.vertices = {s, t}) :
    -- one block of queries: disjoint copies glued only at s and at t
    let U : Network := Gs.foldr (fun G U => ⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩) ⟨{s, t}, []⟩
    -- the single oracle call on the joint network is valid ...
    (⟨U, s, t⟩ : ExactQuery).Valid ∧
    -- ... and its shore answers every query of the block exactly
    ∀ G ∈ Gs, OptimalPair G s t ((O ⟨U, s, t⟩).shore ∩ G.vertices) := by sorry

end ChenCapacityTerminals.Exact.Oracle
