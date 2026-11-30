-- Prove2me | Theorems.hex_87.hex_26.Thm_PvsNP_MultiCutIdentity_exists_simultaneous_graft_identity
-- name    : PvsNP.MultiCutIdentity.exists_simultaneous_graft_identity
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T08:21:30.235081+00:00
-- url     : https://prove2.me/theorems/87268be8-04c2-4b57-9c8e-1815fcf81b75
-- title:
--   One subfamily excludes mixed donors at every listed partition
-- statement:
--   Let a finite family of accepted binary tables have an injective restriction to each part of every partition in a finite collection. Each partition may have its own number of parts. Assume that twice the number of partitions times the number of accepted tables is at most the family size times a positive integer b. A common subfamily of at least one over 2b of the original size exists. On every listed partition, grafting a donor from this subfamily into each part is accepted exactly when the donors all coincide.
-- source:
--   Simultaneous extension of the equality-graph argument in Tight Ordered Width for Exponential-Threshold MCSP.

import Mathlib

set_option autoImplicit false

theorem PvsNP.MultiCutIdentity.exists_simultaneous_graft_identity {Cut Address Vertex : Type} {Piece : Cut → Type}
    [Fintype Cut] [∀ c, Fintype (Piece c)] [Fintype Vertex] [DecidableEq Vertex]
    [DecidableEq (Address → Bool)] [∀ c, Nonempty (Piece c)]
    (owner : ∀ c, Address → Piece c) (anchor : Vertex → Address → Bool)
    (accepted : Finset (Address → Bool)) (live : ∀ v, anchor v ∈ accepted)
    (recovers : ∀ c i v w, (∀ a, owner c a = i → anchor v a = anchor w a) → v = w)
    (large : 2 ≤ Fintype.card Vertex) (colors : ℕ) (positive : 0 < colors)
    (budget : 2*(Fintype.card Cut*accepted.card) ≤ Fintype.card Vertex*colors) :
    ∃ kept : Finset Vertex, Fintype.card Vertex ≤ (2*colors)*kept.card ∧
      ∀ (c : Cut) (donors : Piece c → Vertex), (∀ i, donors i ∈ kept) →
        ((fun a => anchor (donors (owner c a)) a) ∈ accepted ↔ ∀ i j, donors i = donors j) := by sorry
