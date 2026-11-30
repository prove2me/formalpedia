-- Prove2me | Theorems.hex_5a.hex_12.Thm_ChenCapacityTerminals_Exact_Batch_supersink_cut_minimizer
-- name    : ChenCapacityTerminals.Exact.Batch.supersink_cut_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:08:58.295453+00:00
-- url     : https://prove2.me/theorems/5a122b05-06ac-584a-91cc-195d5bf295b6
-- title:
--   Lemma 3.1 flow step: a minimum supersink cut has value $f_D(X)+U|J\setminus X|$ and minimizes $f_D(X)-U|J\cap X|$
-- statement:
--   This is the flow step in the proof of Lemma 3.1 ("One group of terminals, following [Qua26]"): "Add a supersink $z$ and arcs $t\to z$ of capacity $U$ for all $t\in J$. A cut with ordinary sink vertices $X$ has augmented value $f_D(X)+U|J\setminus X|$. Thus any minimum cut gives the stated minimizer." It justifies the closing sentence of the lemma: "A single fixed-pair flow finds such a $B$."
--
--   Let $D$ be a directed graph with root $q$, nonroot set $N$, and arc capacities $c$. For $X\subseteq N$ let $f_D(X)$ be the total capacity of arcs entering $X$. Let $J$ be a set of terminals and $U$ a real number. Form the augmented network by adding a supersink $z$ and an arc $t\to z$ of capacity $U$ for every $t\in J$. Consider a $q$-to-$z$ cut, given by a sink side $Y$ with $z\in Y$ and $q\notin Y$, and let $X=Y\cap N$ be its ordinary sink vertices.
--   1. The capacity of the arcs entering $Y$ is
--   $$f_D(X)+U\,|J\setminus X| .$$
--   2. Consequently, if $Y$ is a minimum $q$-to-$z$ cut, then $B=Y\cap N$ minimizes the objective of Lemma 3.1:
--   $$f_D(B)-U|J\cap B|\;\le\;f_D(X)-U|J\cap X|\qquad\text{for every }X\subseteq N .$$
--
--   **Formalization Note.** The graph is given by a finite arc set with tail and head maps and every vertex is either $q$ or in $N$. The augmented arcs are `arcs.disjSum J` on the vertex type `V ⊕ Unit`, where `Sum.inr ()` is the supersink.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Lemma 3.1 and its proof: 'Add a supersink z and arcs t->z of capacity U for all t in J. A cut with ordinary sink vertices X has augmented value f_D(X)+U|J\X|. Thus any minimum cut gives the stated minimizer.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem supersink_cut_minimizer {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (q : V) (N : Finset V) (hcover : ∀ v, v ∈ N ∨ v = q) (hq : q ∉ N)
    (J : Finset V) (U : ℝ) :
    let f : Finset V → ℝ := fun X => arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0
    let aug : Finset (V ⊕ Unit) → ℝ := fun Y =>
      (arcs.disjSum J).sum fun a =>
        if Sum.elim (fun e => (Sum.inl (tl e) : V ⊕ Unit)) (fun v => (Sum.inl v : V ⊕ Unit)) a ∉ Y ∧
           Sum.elim (fun e => (Sum.inl (hd e) : V ⊕ Unit)) (fun _ => (Sum.inr () : V ⊕ Unit)) a ∈ Y
        then Sum.elim c (fun _ => U) a else 0
    -- the augmented cut with sink side Y has value f(X) + U |J \ X|, X the ordinary sink vertices
    (∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (Sum.inl q : V ⊕ Unit) ∉ Y →
      aug Y = f (N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) +
        U * (J \ N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y).card) ∧
    -- hence the sink vertices of a minimum q-to-z cut minimize f(X) - U |J ∩ X|
    ∀ Y : Finset (V ⊕ Unit), Sum.inr () ∈ Y → (Sum.inl q : V ⊕ Unit) ∉ Y →
      (∀ Y' : Finset (V ⊕ Unit), Sum.inr () ∈ Y' → (Sum.inl q : V ⊕ Unit) ∉ Y' → aug Y ≤ aug Y') →
      ∀ X ⊆ N, f (N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y) -
          U * (J ∩ N.filter fun v => (Sum.inl v : V ⊕ Unit) ∈ Y).card ≤
        f X - U * (J ∩ X).card := by sorry

end ChenCapacityTerminals.Exact.Batch
