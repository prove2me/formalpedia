-- Prove2me | Theorems.hex_79.hex_c8.Thm_ChenCapacityTerminals_Exact_Arb_oracle_threshold_test
-- name    : ChenCapacityTerminals.Exact.Arb.oracle_threshold_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:09:41.450995+00:00
-- url     : https://prove2.me/theorems/79c8d55a-32c6-5666-9404-cc536f615c77
-- title:
--   Corollary 5.1 second phase: the cheapest oracle shore is below $q$ iff the fractional arboricity exceeds $q$
-- statement:
--   This is the second phase of the threshold test in the proof of Corollary 5.1 of the source (weighted arboricity), with the rooted minimum cut computed by a lawful exact oracle: "If feasible, direct each assigned share to its endpoint from the other endpoint. With $a_v$ the total assigned at $v$, add $r\to v$ of weight $q-a_v$. The entering capacity of a nonempty set $U$ excluding $r$ is now $q|U|-c(E[U])$ ... A singleton has value $q$, so the rooted minimum is strictly less than $q$ exactly when $\Gamma_f>q$."
--
--   Let $O$ be a lawful exact oracle, and let $V\ne\emptyset$ be a vertex set with a fresh root $r\notin V$. Consider loopless undirected edge records $\{x_e,y_e\}\subseteq V$ with weights $c_e$, and a feasible assignment of shares: $0\le s_e\le c_e$ to $x_e$ and $c_e-s_e$ to $y_e$, with total load $a_v\le q$ at every $v$. Let $D$ be the directed network on $V\cup\{r\}$ with:
--   1. an arc $y_e\to x_e$ of capacity $s_e$ and an arc $x_e\to y_e$ of capacity $c_e-s_e$ for each edge;
--   2. an arc $r\to v$ of capacity $q-a_v$ for each $v\in V$.
--
--   For $t\in V$ let $X_t$ be the shore returned by $O$ on $(D,r,t)$. Then a cheapest shore exists, and for every $t$ with $f_D(X_t)\le f_D(X_s)$ for all $s\in V$:
--   $$
--   f_D(X_t)<q\iff \exists\,U\subseteq V,\ |U|\ge2,\ c(E[U])>q\,(|U|-1),
--   $$
--   where $c(E[U])$ is the total weight of the edges with both ends in $U$. The right-hand side says that the fractional arboricity exceeds $q$. So $|V|$ oracle calls decide the threshold.
--
--   **Formalization Note.** Edges are a `List (Arc × ℝ)` of records and shares, and the oracle is `LawfulExactOracle`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), proof of Corollary 5.1: 'add r -> v of weight q - a_v. The entering capacity of a nonempty set U excluding r is now q|U| - c(E[U]) ... the rooted minimum is strictly less than q exactly when Gamma_f > q.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Arb

theorem oracle_threshold_test (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (V : Finset ℕ) (hVne : V.Nonempty) (r : ℕ) (hr : r ∉ V) (q : ℝ) (edges : List (Arc × ℝ))
    (hE : ∀ e ∈ edges, e.1.tail ∈ V ∧ e.1.head ∈ V ∧ e.1.tail ≠ e.1.head)
    -- a feasible assignment: shares within [0, c], every load at most q
    (hshare : ∀ e ∈ edges, 0 ≤ e.2 ∧ e.2 ≤ e.1.capacity) :
    let load : ℕ → ℝ := fun v => (edges.map fun e => (if e.1.tail = v then e.2 else 0) +
      (if e.1.head = v then e.1.capacity - e.2 else 0)).sum
    let D : Network := ⟨insert r V,
      (edges.map fun e => (⟨e.1.head, e.1.tail, e.2⟩ : Arc)) ++
      (edges.map fun e => (⟨e.1.tail, e.1.head, e.1.capacity - e.2⟩ : Arc)) ++
      (V.toList.map fun v => (⟨r, v, q - load v⟩ : Arc))⟩
    let inside : Finset ℕ → ℝ := fun U =>
      (edges.map fun e => if e.1.tail ∈ U ∧ e.1.head ∈ U then e.1.capacity else 0).sum
    (∀ v ∈ V, load v ≤ q) →
    -- one oracle query (D, r, t) per vertex t; a cheapest shore exists ...
    (∃ t ∈ V, ∀ s ∈ V, cut D (O ⟨D, r, t⟩).shore ≤ cut D (O ⟨D, r, s⟩).shore) ∧
    -- ... and it costs less than q exactly when the fractional arboricity exceeds q
    ∀ t ∈ V, (∀ s ∈ V, cut D (O ⟨D, r, t⟩).shore ≤ cut D (O ⟨D, r, s⟩).shore) →
      (cut D (O ⟨D, r, t⟩).shore < q ↔
        ∃ U ⊆ V, 2 ≤ U.card ∧ q * ((U.card : ℝ) - 1) < inside U) := by sorry

end ChenCapacityTerminals.Exact.Arb
