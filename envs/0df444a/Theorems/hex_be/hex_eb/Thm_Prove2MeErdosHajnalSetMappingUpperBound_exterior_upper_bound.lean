-- Prove2me | Theorems.hex_be.hex_eb.Thm_Prove2MeErdosHajnalSetMappingUpperBound_exterior_upper_bound
-- name    : Prove2MeErdosHajnalSetMappingUpperBound.exterior_upper_bound
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:33:10.564721+00:00
-- url     : https://prove2.me/theorems/beebcd22-f671-5ba3-8ae5-eb332c5df109
-- title:
--   Exterior set-mapping threshold upper bound for all sufficiently large n
-- statement:
--   There are absolute constants C and N such that for all n≥N an exterior-naming map makes all h-point sets see every name, for some h≤n at most log₂ n+log₂ log₂ n+C. [Original source](https://www.erdosproblems.com/624) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hajnal-set-mapping/PROOF.md)
-- source:
--   Erdős–Hajnal, 1968 paper pp. 345–348 and Erdős Problem 624, https://www.erdosproblems.com/624

import Definitions.hex_57.hex_3c.Def_Prove2MeErdosHajnalSetMappingUpperBound

open Prove2MeErdosHajnalSetMappingUpperBound

open scoped BigOperators

theorem Prove2MeErdosHajnalSetMappingUpperBound.exterior_upper_bound :
    ∃ C : ℝ, ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ h : ℕ, h ≤ n ∧ (h : ℝ) ≤ log2 n+log2 (log2 n)+C ∧
      ∃ f : Finset (Fin n) → Fin n, Exterior f ∧ ExteriorCovers f h := by sorry
