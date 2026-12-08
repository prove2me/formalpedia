-- Prove2me | Theorems.hex_64.hex_a3.Thm_Prove2MeSeparableDerangements_slower_than_every_power
-- name    : Prove2MeSeparableDerangements.slower_than_every_power
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:57:42.655854+00:00
-- url     : https://prove2.me/theorems/64a34b86-1185-5e8d-b5ef-dcbb10fde85a
-- title:
--   The proportion decays more slowly than every inverse power
-- statement:
--   For every positive real ε, n^ε times the proportion of separable permutations of length n with no fixed point tends to positive infinity. [Original source](https://arxiv.org/html/2608.27583v1#S7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/separable-derangements-limit/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/separable-derangements-limit/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/separable-derangements-limit/FORMALIZATION.md)
-- source:
--   Dougherty-Bliss–Galván–Polley–Shuster, Enumerating separable derangements, Conjectures 14 and 15, https://arxiv.org/html/2608.27583v1#S7

import Definitions.hex_44.hex_75.Def_Prove2MeSeparableDerangements

open Prove2MeSeparableDerangements

open scoped BigOperators

theorem Prove2MeSeparableDerangements.slower_than_every_power (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ)^ε * proportion n) Filter.atTop Filter.atTop := by sorry
