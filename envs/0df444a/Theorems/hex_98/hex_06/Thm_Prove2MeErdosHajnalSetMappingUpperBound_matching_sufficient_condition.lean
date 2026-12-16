-- Prove2me | Theorems.hex_98.hex_06.Thm_Prove2MeErdosHajnalSetMappingUpperBound_matching_sufficient_condition
-- name    : Prove2MeErdosHajnalSetMappingUpperBound.matching_sufficient_condition
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:34:34.811606+00:00
-- url     : https://prove2.me/theorems/9806fb44-0e7c-57a6-94fe-28afa73f77d7
-- title:
--   Exact finite sufficient condition for full color coverage
-- statement:
--   For 2≤h≤n and q≥2, if binomial(n,h−1) binomial((n−h+1)q,h+1) exp(−(h+1)(2^(h−1)−h)/q)<1, there is a q-coloring of all subsets such that every h-set sees all colors on its subsets. [Original source](https://www.erdosproblems.com/624) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hajnal-set-mapping/PROOF.md)
-- source:
--   Erdős–Hajnal, 1968 paper pp. 345–348 and Erdős Problem 624, https://www.erdosproblems.com/624

import Definitions.hex_57.hex_3c.Def_Prove2MeErdosHajnalSetMappingUpperBound

open Prove2MeErdosHajnalSetMappingUpperBound

open scoped BigOperators

theorem Prove2MeErdosHajnalSetMappingUpperBound.matching_sufficient_condition (n h q : ℕ) (h₂ : 2 ≤ h) (hn : h ≤ n) (hq : 2 ≤ q)
    (H : (n.choose (h-1) : ℝ)*(((n-h+1)*q).choose (h+1) : ℝ)*
      Real.exp (-((h+1 : ℕ) : ℝ)*((2^(h-1)-h : ℕ) : ℝ)/q) < 1) :
    ∃ f : Finset (Fin n) → Fin q, Covers f h := by sorry
