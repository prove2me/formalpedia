-- Prove2me | Theorems.hex_5d.hex_54.Thm_ChenCapacityTerminals_Exact_Arb_assignment_network_oracle_test
-- name    : ChenCapacityTerminals.Exact.Arb.assignment_network_oracle_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:01:50.781237+00:00
-- url     : https://prove2.me/theorems/5d54d4b0-3173-5a22-a218-2991f6fdad1e
-- title:
--   Corollary 5.1 first phase: one oracle call on the edge-vertex network detects $c(E[U])>q|U|$
-- statement:
--   This is the first phase of the threshold test in the proof of Corollary 5.1 of the source (weighted arboricity), with the fixed-pair flow made by a lawful exact oracle on the mission's network type. The source describes it as follows: "For rational $q\ge0$, try to distribute each edge's weight between its two endpoints so that every vertex is assigned at most $q$. To test feasibility by a fixed-pair flow, feed $c_e$ to an edge-vertex, allow it to send flow to either endpoint on an arc of capacity greater than $c(E)$, and give each endpoint an arc of capacity $q$ to the sink. If some source arc cannot be saturated, a cut in this network gives a vertex set $U$ with $c(E[U])>q|U|$."
--
--   Let $O$ be a lawful exact oracle and $q\ge0$. Let $V$ be a vertex set with a source $s\notin V$ and a sink $z\notin V$, $s\ne z$. Let the edge records be $(\ell_e,x_e,y_e,c_e)$ with:
--   1. endpoints $x_e,y_e\in V$ and weight $c_e\ge0$;
--   2. pairwise distinct edge-vertex labels $\ell_e\notin V\cup\{s,z\}$.
--
--   Put $K=c(E)+1$, where $c(E)=\sum_e c_e$. Let $A$ be the network on $V\cup\{s,z\}\cup\{\ell_e\}$ with arcs:
--   - $s\to\ell_e$ of capacity $c_e$;
--   - $\ell_e\to x_e$ and $\ell_e\to y_e$ of capacity $K$;
--   - $v\to z$ of capacity $q$ for every $v\in V$.
--
--   Let $X$ be the shore returned by $O$ on $(A,s,z)$. Then $(A,s,z)$ is a valid query, and some source arc is unsaturated, i.e. the minimum cut is below $c(E)$, exactly when the assignment is infeasible:
--   $$
--   f_A(X)<c(E)\iff\exists\,U\subseteq V:\ c(E[U])>q\,|U|,
--   $$
--   where $c(E[U])$ is the total weight of the edges with both endpoints in $U$.
--
--   **Formalization Note.** Edges are a `List (ℕ × ℕ × ℕ × ℝ)` of records (label, $x$, $y$, $c$), and the oracle is `LawfulExactOracle`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), proof of Corollary 5.1: 'feed c_e to an edge-vertex, allow it to send flow to either endpoint on an arc of capacity greater than c(E), and give each endpoint an arc of capacity q to the sink. If some source arc cannot be saturated, a cut in this network gives a vertex set U with c(E[U]) > q|U|.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Arb

theorem assignment_network_oracle_test (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (V : Finset ℕ) (s z : ℕ) (q : ℝ) (hq : 0 ≤ q)
    -- edge records (label of the edge-vertex, endpoint x, endpoint y, weight c)
    (edges : List (ℕ × ℕ × ℕ × ℝ))
    (hsV : s ∉ V) (hzV : z ∉ V) (hsz : s ≠ z)
    (hlab : ∀ e ∈ edges, e.1 ∉ V ∧ e.1 ≠ s ∧ e.1 ≠ z)
    (hnd : (edges.map fun e => e.1).Nodup)
    (hend : ∀ e ∈ edges, e.2.1 ∈ V ∧ e.2.2.1 ∈ V)
    (hc : ∀ e ∈ edges, 0 ≤ e.2.2.2) :
    -- capacity K exceeding the total weight c(E)
    let K : ℝ := (edges.map fun e => e.2.2.2).sum + 1
    -- the assignment network: s feeds c_e to each edge-vertex, which may send it to either
    -- endpoint on an arc of capacity K; each original vertex has an arc of capacity q to z
    let A : Network := ⟨insert s (insert z (V ∪ (edges.map fun e => e.1).toFinset)),
      (edges.flatMap fun e => [(⟨s, e.1, e.2.2.2⟩ : Arc), ⟨e.1, e.2.1, K⟩, ⟨e.1, e.2.2.1, K⟩]) ++
        V.toList.map fun v => (⟨v, z, q⟩ : Arc)⟩
    -- c(E[U]) = weight of the edges with both endpoints in U
    let inside : Finset ℕ → ℝ := fun U =>
      (edges.map fun e => if e.2.1 ∈ U ∧ e.2.2.1 ∈ U then e.2.2.2 else 0).sum
    -- one oracle call (A, s, z) is valid, and some source arc is unsaturated (the returned cut
    -- is below c(E)) iff some vertex set U carries more than q |U| of internal weight
    (⟨A, s, z⟩ : ExactQuery).Valid ∧
    (cut A (O ⟨A, s, z⟩).shore < (edges.map fun e => e.2.2.2).sum ↔
      ∃ U ⊆ V, q * (U.card : ℝ) < inside U) := by sorry

end ChenCapacityTerminals.Exact.Arb
