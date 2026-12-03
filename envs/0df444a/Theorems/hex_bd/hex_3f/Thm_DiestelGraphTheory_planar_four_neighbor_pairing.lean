-- Prove2me | Theorems.hex_bd.hex_3f.Thm_DiestelGraphTheory_planar_four_neighbor_pairing
-- name    : DiestelGraphTheory.planar_four_neighbor_pairing
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-02T23:18:50.084363+00:00
-- url     : https://prove2.me/theorems/bd3f557e-da64-569e-9b8a-e3f38fe703ab
-- title:
--   One pairing of four neighbours in a planar graph forces the connecting walks to meet
-- statement:
--   Choose four distinct neighbours of a vertex in a planar graph. There is a pairing of those neighbours such that any two walks connecting the respective pairs after deletion of the central vertex share a vertex. The cyclic order of the four incident edges in a plane drawing supplies the pairing of opposite positions.
-- source:
--   R. Diestel, Graph Theory, 6th ed. (2025), Proposition 5.1.2, pp. 124–125, first proof. The uncoloured alternating-path separation used in the Kempe argument. https://diestel-graph-theory.com/basic.html

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

namespace DiestelGraphTheory

theorem planar_four_neighbor_pairing {V : Type*} (G : SimpleGraph V) (hG : IsPlanar G)
    (v : V) (x : Fin 4 ↪ ({v}ᶜ : Set V)) (hAdj : ∀ i, G.Adj v (x i).val) :
    ∃ σ : Equiv.Perm (Fin 4),
      ∀ (p : (G.induce ({v}ᶜ : Set V)).Walk (x (σ 0)) (x (σ 2)))
        (q : (G.induce ({v}ᶜ : Set V)).Walk (x (σ 1)) (x (σ 3))),
        ∃ w, w ∈ p.support ∧ w ∈ q.support := by sorry

end DiestelGraphTheory
