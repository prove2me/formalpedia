-- Prove2me | Theorems.hex_84.hex_c7.Thm_Prove2MeBlazsikLemonsRainbowBlocks_rainbow_blocks
-- name    : Prove2MeBlazsikLemonsRainbowBlocks.rainbow_blocks
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:37:48.105752+00:00
-- url     : https://prove2.me/theorems/84c7e696-9ad7-51e6-9e82-1b6a81d8261b
-- title:
--   A proper weak coloring rainbow in every prescribed block
-- statement:
--   For every finite hypergraph with edges of size at least two and no one-point intersection between distinct edges, every partition of the vertex set into blocks of a common size b≥2 admits a b-coloring nonconstant on each hyperedge and bijective on every block. [Original source](https://arxiv.org/abs/2406.12118) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/blazsik-lemons-one-intersection/PROOF.md)
-- source:
--   Blázsik and Lemons, Conjecture 3.1, independent edge class with prescribed rainbow blocks, https://arxiv.org/abs/2406.12118

import Definitions.hex_7d.hex_97.Def_Prove2MeBlazsikLemonsRainbowBlocks

open Prove2MeBlazsikLemonsRainbowBlocks

open scoped BigOperators

theorem Prove2MeBlazsikLemonsRainbowBlocks.rainbow_blocks {V : Type*} [Fintype V] [DecidableEq V] (b : ℕ) (hb : 2 ≤ b)
    (F P : Finset (Finset V))
    (hs : ∀ e ∈ F, 2 ≤ e.card)
    (hi : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card ≠ 1)
    (hP : EqualPartition b P) :
    ∃ c : V → Fin b, (∀ e ∈ F, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v) ∧
      ∀ B ∈ P, Function.Bijective (fun u : (B : Set V) => c u.val) := by sorry
