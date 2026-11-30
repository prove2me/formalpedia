-- Prove2me | Theorems.hex_60.hex_7e.Thm_SharedOffsetMinimax_exact_minimum
-- name    : SharedOffsetMinimax.exact_minimum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:19:25.685614+00:00
-- url     : https://prove2.me/theorems/607ef113-dd31-5624-8ca1-5f14ac72a4cf
-- title:
--   The exact minimax loss of a shared offset
-- statement:
--   Let a nonempty finite family of closed intervals [lᵢ,rᵢ] lie inside a common feasible closed interval [lo,hi]. For a shared offset b, each objective incurs loss equal to the distance from b to its own interval. Let L=maxᵢ lᵢ and R=minᵢ rᵢ. There is a feasible b making every individual loss zero if and only if L≤R. A feasible b attaining the minimum possible maximum loss is (L+R)/2, and the exact minimum is max(0,(L−R)/2). This statement concerns marginal objective losses only; it does not assert joint feasibility of hidden weights in any application.
-- source:
--   S02 candidate event S02:316; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_64.hex_7b.Def_T69S02SharedOffset

theorem SharedOffsetMinimax.exact_minimum {n : ℕ} (lo hi : ℝ) (left right : SharedOffsetMinimax.Index n → ℝ) (h : SharedOffsetMinimax.ValidIntervals lo hi left right) : ((∃ b : ℝ, lo ≤ b ∧ b ≤ hi ∧ SharedOffsetMinimax.AllIndividuallyOptimal left right b) ↔ SharedOffsetMinimax.maxLeft left ≤ SharedOffsetMinimax.minRight right) ∧ (lo ≤ SharedOffsetMinimax.midpoint left right ∧ SharedOffsetMinimax.midpoint left right ≤ hi ∧ SharedOffsetMinimax.maximumLoss left right (SharedOffsetMinimax.midpoint left right) = max 0 ((SharedOffsetMinimax.maxLeft left - SharedOffsetMinimax.minRight right) / 2) ∧ ∀ b : ℝ, lo ≤ b → b ≤ hi → SharedOffsetMinimax.maximumLoss left right (SharedOffsetMinimax.midpoint left right) ≤ SharedOffsetMinimax.maximumLoss left right b) := by sorry
