-- Prove2me | Theorems.hex_95.hex_2a.Thm_ChenCapacityTerminals_Exact_Arb_assignment_network_entering
-- name    : ChenCapacityTerminals.Exact.Arb.assignment_network_entering
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:43:11.486142+00:00
-- url     : https://prove2.me/theorems/952aa135-e768-4221-b060-b9a630e1d33d
-- title:
--   Corollary 5.1: entering capacity $q|U|-c(E[U])$ in the arboricity assignment network
-- statement:
--   This is the entering-capacity identity in the proof of Corollary 5.1 (weighted arboricity).
--
--   Let an undirected multigraph have edge records $e$ with endpoints $p_1(e),p_2(e)$ and weights $c(e)$. Fix a threshold $q$ and an assignment that gives the share $s(e)$ of edge $e$ to $p_1(e)$ and the share $c(e)-s(e)$ to $p_2(e)$. Write $a_x$ for the total share assigned to vertex $x$. The directed network has:
--
--   - for each edge, an arc $p_2(e)\to p_1(e)$ of weight $s(e)$ and an arc $p_1(e)\to p_2(e)$ of weight $c(e)-s(e)$ ("direct each assigned share to its endpoint from the other endpoint");
--   - for each vertex $x$, an arc $r\to x$ of weight $q-a_x$.
--
--   For a vertex set $U$ not containing $r$, write $f(U)$ for its entering capacity and $c(E[U])$ for the total weight of edges with both endpoints in $U$. Then:
--
--   1. for every $U$,
--   $$f(U)=q\,|U|-c(E[U]);$$
--   2. $q|U|-c(E[U])<q$ if and only if $c(E[U])>q\,(|U|-1)$;
--   3. if the graph is loopless, every singleton has value exactly $q$.
--
--   Hence the rooted minimum cut is below $q$ exactly when some $U$ with $|U|\ge2$ has $c(E[U])/(|U|-1)>q$, that is, when the fractional arboricity $\Gamma_f$ exceeds $q$. This is the comparison used in the threshold test.
--
--   **Formalization Note.** The identity holds for arbitrary real shares, so feasibility of the assignment ($0\le s(e)\le c(e)$, $a_x\le q$) is not assumed; it only guarantees that the capacities are nonnegative.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1: 'With a_v the total assigned at v, add r→v of weight q−a_v. The entering capacity of a nonempty set U excluding r is now q|U| − c(E[U]) ... A singleton has value q, so the rooted minimum is strictly less than q exactly when Γf > q.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

open Finset in
theorem assignment_network_entering {V E : Type} [DecidableEq V] (edges : Finset E) (p₁ p₂ : E → V)
    (c s : E → ℝ) (q : ℝ) :
    (∀ U : Finset V,
      ((U.sum fun x => q - edges.sum fun e =>
          (if p₁ e = x then s e else 0) + (if p₂ e = x then c e - s e else 0)) +
        (edges.sum fun e => if p₂ e ∉ U ∧ p₁ e ∈ U then s e else 0) +
        (edges.sum fun e => if p₁ e ∉ U ∧ p₂ e ∈ U then c e - s e else 0)) =
      q * U.card - edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) ∧
    (∀ U : Finset V,
      q * U.card - (edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) < q ↔
        q * ((U.card : ℝ) - 1) < edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) ∧
    ((∀ e ∈ edges, p₁ e ≠ p₂ e) → ∀ x : V,
      q * ({x} : Finset V).card -
        (edges.sum fun e => if p₁ e ∈ ({x} : Finset V) ∧ p₂ e ∈ ({x} : Finset V) then c e else 0) = q) := by sorry

end ChenCapacityTerminals.Exact.Arb
