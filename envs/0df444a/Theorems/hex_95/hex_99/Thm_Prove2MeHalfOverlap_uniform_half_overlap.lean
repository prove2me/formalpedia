-- Prove2me | Theorems.hex_95.hex_99.Thm_Prove2MeHalfOverlap_uniform_half_overlap
-- name    : Prove2MeHalfOverlap.uniform_half_overlap
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:53:09.815012+00:00
-- url     : https://prove2.me/theorems/95996af9-e2b0-5981-8394-65fab58fc302
-- title:
--   Uniform hypergraph with bounded edge overlap and exact chromatic number
-- statement:
--   For each n ≥ 2, there is a set of aleph two edges on aleph two vertices, each edge of cardinality 2n and any two different edges intersecting in at most n vertices. Some coloring by aleph one colors has no monochromatic edge and every coloring by natural numbers has one. [Original source](https://users.renyi.hu/~p_erdos/1975-24.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-half-overlap-hypergraphs/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-half-overlap-hypergraphs/REVIEW.md)
-- source:
--   Erdős, Galvin and Hajnal, On set systems having large chromatic number and not containing prescribed subsystems (1975), Problem 11, §15, https://users.renyi.hu/~p_erdos/1975-24.pdf

import Definitions.hex_7a.hex_bf.Def_Prove2MeHalfOverlap

open Prove2MeHalfOverlap

open scoped BigOperators Classical

theorem Prove2MeHalfOverlap.uniform_half_overlap (n : ℕ) (hn : 2 ≤ n) :
    ∃ (E : Set (Finset Vertices)),
      Cardinal.mk ↥E = Cardinal.aleph 2 ∧
      (∀ e ∈ E, e.card = 2*n) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ n) ∧
      (∃ c : Vertices → Colors, Proper E c) ∧
      ¬ ∃ c : Vertices → ℕ, Proper E c := by sorry
