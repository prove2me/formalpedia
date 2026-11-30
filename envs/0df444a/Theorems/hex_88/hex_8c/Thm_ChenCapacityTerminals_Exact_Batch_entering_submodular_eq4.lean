-- Prove2me | Theorems.hex_88.hex_8c.Thm_ChenCapacityTerminals_Exact_Batch_entering_submodular_eq4
-- name    : ChenCapacityTerminals.Exact.Batch.entering_submodular_eq4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:05.69774+00:00
-- url     : https://prove2.me/theorems/888cb2de-ca8e-535b-9b9f-95d1b9da4889
-- title:
--   Lemma 3.1, Eq. (4): entering capacity is submodular and $f(S)-f(S\cap B)\ge U|J\cap(S\setminus B)|$
-- statement:
--   This is the submodularity step in the proof of Lemma 3.1 (one group of terminals): Eq. (4).
--
--   Let $D$ be a digraph with arcs $e$ from $\mathrm{tl}(e)$ to $\mathrm{hd}(e)$ and nonnegative capacities $c_e$. For a vertex set $X$, write
--   $$f(X)=\sum_{e:\ \mathrm{tl}(e)\notin X,\ \mathrm{hd}(e)\in X}c_e$$
--   for its entering capacity. Let $J$ be a group of terminals, let $U$ be a threshold, and let $B$ minimize $f(X)-U|J\cap X|$ over all vertex sets $X$.
--
--   1. **Submodularity.** The entering-cut function is submodular: for all $S,T$,
--   $$f(S\cup T)+f(S\cap T)\le f(S)+f(T).$$
--   2. **Eq. (4).** For every $S$,
--   $$f(S)-f(S\cap B)\ge U\,|J\cap(S\setminus B)| .$$
--
--   In the paper, comparison with $B\cup S$ gives $f(B\cup S)-f(B)\ge U|J\cap(S\setminus B)|$, and "the directed entering-cut function is submodular, as can also be checked on each arc. Hence (4)." Eq. (4) then yields the first two claims of Lemma 3.1.
--
--   **Formalization Note.** Vertex sets range over all finite sets; restricting to sets of nonroots changes nothing in the argument.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Lemma 3.1: 'comparison with B∪S gives fD(B∪S)−fD(B) ≥ U|J∩(S\B)|. The directed entering-cut function is submodular, as can also be checked on each arc. Hence fD(S)−fD(S∩B) ≥ U|J∩(S\B)|. (4)'.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

open Finset in
theorem entering_submodular_eq4 {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (U : ℝ) (J B : Finset V)
    (hB : ∀ X : Finset V,
      (arcs.sum fun e => if tl e ∉ B ∧ hd e ∈ B then c e else 0) - U * (J ∩ B).card ≤
      (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J ∩ X).card) :
    (∀ S T : Finset V,
      (arcs.sum fun e => if tl e ∉ S ∪ T ∧ hd e ∈ S ∪ T then c e else 0) +
      (arcs.sum fun e => if tl e ∉ S ∩ T ∧ hd e ∈ S ∩ T then c e else 0) ≤
      (arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) +
      (arcs.sum fun e => if tl e ∉ T ∧ hd e ∈ T then c e else 0)) ∧
    ∀ S : Finset V,
      U * (J ∩ (S \ B)).card ≤
      (arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) -
      (arcs.sum fun e => if tl e ∉ S ∩ B ∧ hd e ∈ S ∩ B then c e else 0) := by sorry

end ChenCapacityTerminals.Exact.Batch
