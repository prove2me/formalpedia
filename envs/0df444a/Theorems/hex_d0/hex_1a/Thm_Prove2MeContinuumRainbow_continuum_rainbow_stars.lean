-- Prove2me | Theorems.hex_d0.hex_1a.Thm_Prove2MeContinuumRainbow_continuum_rainbow_stars
-- name    : Prove2MeContinuumRainbow.continuum_rainbow_stars
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:50:23.068489+00:00
-- url     : https://prove2.me/theorems/d01a02c1-94e8-5309-b181-fcfca12cbaa2
-- title:
--   Countable-color rainbow stars with no short odd cycles
-- statement:
--   For each positive integer n there is a simple graph whose vertices and edge labels are indexed by reals, with no cycle of any odd length from 3 to 2n+1, such that every coloring with natural-number colors has a vertex with a same-color neighbor on every real label. [Original source](https://users.renyi.hu/~p_erdos/1975-24.pdf#page=38) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-continuum-rainbow-star/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-continuum-rainbow-star/REVIEW.md)
-- source:
--   Erdős, Galvin and Hajnal, On set systems having large chromatic number and not containing prescribed subsystems (1975), Definition 6.3 and Problem 6, p. 462, https://users.renyi.hu/~p_erdos/1975-24.pdf#page=38

import Definitions.hex_49.hex_ba.Def_Prove2MeContinuumRainbow

open Prove2MeContinuumRainbow

open scoped BigOperators

theorem Prove2MeContinuumRainbow.continuum_rainbow_stars (n : ℕ) (hn : 0 < n) :
    ∃ (G : SimpleGraph ℝ) (label : Sym2 ℝ → ℝ),
      (∀ i : ℕ, 1 ≤ i → i ≤ n → NoCycle G (2*i+1)) ∧
      RainbowStar (C := ℕ) G label := by sorry
