-- Prove2me | Theorems.hex_87.hex_12.Thm_edge_reconstruction_density_reduction
-- name    : edge_reconstruction_density_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:26:24.623264+00:00
-- url     : https://prove2.me/theorems/871212ba-03be-55b8-81d1-380ef7ab9189
-- title:
--   Density-regime split for Harary edge reconstruction conjecture
-- statement:
--   Splits the edge reconstruction conjecture for graphs with at least 4 edges into Lovasz (C(n,2) < 2m), Muller (n! < 2^(m-1)), and the remaining sparse regime.

import Mathlib

open SimpleGraph

theorem edge_reconstruction_density_reduction
    (h1 : ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
      (Fintype.card V).choose 2 < 2 * G.edgeSet.ncard →
      (∃ σ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((σ e : H.edgeSet) : Sym2 V)})) →
      Nonempty (G ≃g H))
    (h2 : ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
      Nat.factorial (Fintype.card V) < 2 ^ (G.edgeSet.ncard - 1) →
      (∃ σ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((σ e : H.edgeSet) : Sym2 V)})) →
      Nonempty (G ≃g H))
    (h3 : ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
      4 ≤ G.edgeSet.ncard →
      2 * G.edgeSet.ncard ≤ (Fintype.card V).choose 2 →
      2 ^ (G.edgeSet.ncard - 1) ≤ Nat.factorial (Fintype.card V) →
      (∃ σ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((σ e : H.edgeSet) : Sym2 V)})) →
      Nonempty (G ≃g H)) :
    ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
      4 ≤ G.edgeSet.ncard →
      (∃ σ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
        Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((σ e : H.edgeSet) : Sym2 V)})) →
      Nonempty (G ≃g H) := by sorry
