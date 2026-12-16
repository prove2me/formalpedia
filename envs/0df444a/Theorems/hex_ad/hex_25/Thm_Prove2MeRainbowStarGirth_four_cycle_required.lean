-- Prove2me | Theorems.hex_ad.hex_25.Thm_Prove2MeRainbowStarGirth_four_cycle_required
-- name    : Prove2MeRainbowStarGirth.four_cycle_required
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T04:55:27.644486+00:00
-- url     : https://prove2.me/theorems/ad25d41a-7188-5d7e-968f-0aee84a381b3
-- title:
--   Two colors prevent a rainbow star in every C₄-free countable graph
-- statement:
--   For every countable simple graph with no four-cycle and every labeling of its edges by natural numbers, there is a two-coloring in which every vertex misses at least one incident label among neighbors of its own color. [Original source](https://users.renyi.hu/~p_erdos/1975-24.pdf#page=42) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-rainbow-star-girth/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-rainbow-star-girth/REVIEW.md)
-- source:
--   Erdős, Galvin and Hajnal, On set systems having large chromatic number and not containing prescribed subsystems (1975), Definition 6.3 and Problem 7, p. 466, https://users.renyi.hu/~p_erdos/1975-24.pdf#page=42

import Definitions.hex_f2.hex_db.Def_Prove2MeRainbowStarGirth

open Prove2MeRainbowStarGirth

open scoped BigOperators

theorem Prove2MeRainbowStarGirth.four_cycle_required {V : Type} [Countable V] (G : SimpleGraph V) (hG : NoCycle G 4)
    (label : Sym2 V → ℕ) :
    ¬ RainbowStar (C := Bool) G label := by sorry
