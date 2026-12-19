-- Prove2me | Theorems.hex_6c.hex_67.Thm_total_coloring_core_peeling_reduction
-- name    : total_coloring_core_peeling_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:33:53.325822+00:00
-- url     : https://prove2.me/theorems/6c6708e0-f7ed-5fa5-9c85-7c3f8c2c0d58
-- title:
--   Core-peeling reduction for the Total Coloring Conjecture
-- statement:
--   Reduces the Total Coloring Conjecture to odd-order cyclic colorings, the subcubic case, and coloring conflict cores of minimum degree >= Delta + 2.

import Mathlib

open SimpleGraph Finset
open scoped Classical

theorem total_coloring_core_peeling_reduction
    (small : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (q : ℕ), Odd q → Fintype.card V ≤ q → q ≤ G.maxDegree + 2 →
      ∃ c : V ⊕ G.edgeSet → Fin q,
        (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
        (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
          c (Sum.inr e) ≠ c (Sum.inr f)) ∧
        (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e)))
    (subcubic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (¬ ∃ q : ℕ, Odd q ∧ Fintype.card V ≤ q ∧ q ≤ G.maxDegree + 2) →
      G.maxDegree ≤ 3 →
      sInf {n | ∃ c : V ⊕ G.edgeSet → Fin n,
        (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
        (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
          c (Sum.inr e) ≠ c (Sum.inr f)) ∧
        (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))} ≤
      G.maxDegree + 2)
    (core : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (¬ ∃ q : ℕ, Odd q ∧ Fintype.card V ≤ q ∧ q ≤ G.maxDegree + 2) →
      4 ≤ G.maxDegree →
      let R : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop := fun x y =>
        match x, y with
        | .inl u, .inl v => G.Adj u v
        | .inl v, .inr e => v ∈ e.val
        | .inr e, .inl v => v ∈ e.val
        | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ e.val ∧ v ∈ f.val
      ∀ S : Finset (V ⊕ G.edgeSet), S.Nonempty →
        (∀ x ∈ S, G.maxDegree + 2 ≤ (S.filter (R x)).card) →
        ∃ c : V ⊕ G.edgeSet → Fin (G.maxDegree + 2), ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      sInf {n | ∃ c : V ⊕ G.edgeSet → Fin n,
        (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
        (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
          c (Sum.inr e) ≠ c (Sum.inr f)) ∧
        (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))} ≤
      G.maxDegree + 2 := by sorry
