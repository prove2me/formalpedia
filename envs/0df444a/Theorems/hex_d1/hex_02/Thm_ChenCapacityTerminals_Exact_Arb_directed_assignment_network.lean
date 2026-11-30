-- Prove2me | Theorems.hex_d1.hex_02.Thm_ChenCapacityTerminals_Exact_Arb_directed_assignment_network
-- name    : ChenCapacityTerminals.Exact.Arb.directed_assignment_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:18:50.995131+00:00
-- url     : https://prove2.me/theorems/d102ffa8-01c3-5c37-b141-1b00c673412c
-- title:
--   Corollary 5.1: the directed assignment network has $f(U)=q|U|-c(E[U])$, and its rooted minimum is below $q$ iff $\Gamma_f>q$
-- statement:
--   This is the second network in the proof of Corollary 5.1 of the source, built as a mission network: "If feasible, direct each assigned share to its endpoint from the other endpoint. With $a_v$ the total assigned at $v$, add $r\to v$ of weight $q-a_v$. The entering capacity of a nonempty set $U$ excluding $r$ is now $q|U|-c(E[U])$, since internal edges contributed their full weights to the assignments. A singleton has value $q$, so the rooted minimum is strictly less than $q$ exactly when $\Gamma_f>q$."
--
--   Let $V$ be a finite vertex set and $r\notin V$ a new root. Let $E$ be a list of loopless undirected edge records: each edge $e=\{x_e,y_e\}$ has $x_e,y_e\in V$, weight $c_e$, and a share $s_e$ assigned to $x_e$, the remaining $c_e-s_e$ going to $y_e$. Write
--   $$
--   a_v=\sum_{e:\,x_e=v}s_e+\sum_{e:\,y_e=v}(c_e-s_e),\qquad c(E[U])=\sum_{e:\,x_e,y_e\in U}c_e .
--   $$
--   Let $D$ be the network on $V\cup\{r\}$ with arcs $y_e\to x_e$ of capacity $s_e$ and $x_e\to y_e$ of capacity $c_e-s_e$ for each edge, and $r\to v$ of capacity $q-a_v$ for each $v\in V$. Then:
--   1. if the assignment is feasible ($0\le s_e\le c_e$ and $a_v\le q$ for all $v$), then $D$ is a valid network;
--   2. $f_D(U)=q|U|-c(E[U])$ for every $U\subseteq V$;
--   3. $f_D(\{v\})=q$ for every $v\in V$;
--   4. some rooted sink side of $D$ has value below $q$ if and only if some $U\subseteq V$ with $|U|\ge2$ satisfies $c(E[U])>q(|U|-1)$, that is, $\Gamma_f>q$.
--
--   **Formalization Note.** The edge records are pairs (`Arc`, share): the arc's tail and head are the two endpoints and its capacity is $c_e$. $D$ is an explicit `Network`, and rooted sink sides are the mission predicate `RootSide`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1, second paragraph: 'If feasible, direct each assigned share to its endpoint from the other endpoint ... The entering capacity of a nonempty set U excluding r is now q|U| - c(E[U]) ... A singleton has value q, so the rooted minimum is strictly less than q exactly when Gamma_f > q.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Arb

theorem directed_assignment_network (V : Finset ℕ) (r : ℕ) (hr : r ∉ V) (q : ℝ) (edges : List (Arc × ℝ))
    -- undirected edge records {x, y} with weight c, loopless, and share s assigned to x
    (hE : ∀ e ∈ edges, e.1.tail ∈ V ∧ e.1.head ∈ V ∧ e.1.tail ≠ e.1.head) :
    -- a v = total share assigned at v
    let load : ℕ → ℝ := fun v => (edges.map fun e => (if e.1.tail = v then e.2 else 0) +
      (if e.1.head = v then e.1.capacity - e.2 else 0)).sum
    -- shares directed to their endpoint from the other endpoint, plus r → v of weight q - a v
    let D : Network := ⟨insert r V,
      (edges.map fun e => (⟨e.1.head, e.1.tail, e.2⟩ : Arc)) ++
      (edges.map fun e => (⟨e.1.tail, e.1.head, e.1.capacity - e.2⟩ : Arc)) ++
      (V.toList.map fun v => (⟨r, v, q - load v⟩ : Arc))⟩
    -- c(E[U]) = weight of the edges with both ends in U
    let inside : Finset ℕ → ℝ := fun U =>
      (edges.map fun e => if e.1.tail ∈ U ∧ e.1.head ∈ U then e.1.capacity else 0).sum
    -- a feasible assignment yields a valid network ...
    ((∀ e ∈ edges, 0 ≤ e.2 ∧ e.2 ≤ e.1.capacity) → (∀ v ∈ V, load v ≤ q) → D.Valid) ∧
    -- ... whose rooted cut values are q |U| - c(E[U]) ...
    (∀ U ⊆ V, cut D U = q * U.card - inside U) ∧
    -- ... singletons cost exactly q ...
    (∀ v ∈ V, cut D {v} = q) ∧
    -- ... so the rooted minimum is below q exactly when some U, |U| ≥ 2, has c(E[U]) > q(|U| - 1)
    ((∃ U, RootSide D r U ∧ cut D U < q) ↔
      ∃ U ⊆ V, 2 ≤ U.card ∧ q * ((U.card : ℝ) - 1) < inside U) := by sorry

end ChenCapacityTerminals.Exact.Arb
