-- Prove2me | Theorems.hex_a4.hex_d1.Thm_Prove2MeRainbowStarGirth_triangle_free_without_infinite_biclique
-- name    : Prove2MeRainbowStarGirth.triangle_free_without_infinite_biclique
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T04:56:40.835487+00:00
-- url     : https://prove2.me/theorems/a4d1809b-cfeb-5c97-9c49-e957ca87ea37
-- title:
--   Sharp triangle-free witness without an infinite biclique
-- statement:
--   There exists a countable triangle-free labeled graph in which every finite vertex coloring has a vertex with same-color neighbors on every natural-number label, and which contains no complete bipartite subgraph with two countably infinite parts. [Original source](https://users.renyi.hu/~p_erdos/1975-24.pdf#page=42) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-rainbow-star-girth/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-rainbow-star-girth/REVIEW.md)
-- source:
--   Erdős, Galvin and Hajnal, On set systems having large chromatic number and not containing prescribed subsystems (1975), Definition 6.3 and Problem 7, p. 466, https://users.renyi.hu/~p_erdos/1975-24.pdf#page=42

import Definitions.hex_f2.hex_db.Def_Prove2MeRainbowStarGirth

open Prove2MeRainbowStarGirth

open scoped BigOperators

theorem Prove2MeRainbowStarGirth.triangle_free_without_infinite_biclique :
    ∃ (G : SimpleGraph ℕ) (label : Sym2 ℕ → ℕ),
      NoCycle G 3 ∧ (∀ k : ℕ, RainbowStar (C := Fin k) G label) ∧
      ¬ ∃ (a b : ℕ ↪ ℕ), ∀ i j, G.Adj (a i) (b j) := by sorry
