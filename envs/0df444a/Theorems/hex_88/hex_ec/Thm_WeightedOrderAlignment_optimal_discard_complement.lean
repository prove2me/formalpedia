-- Prove2me | Theorems.hex_88.hex_ec.Thm_WeightedOrderAlignment_optimal_discard_complement
-- name    : WeightedOrderAlignment.optimal_discard_complement
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-29T12:27:32.034227+00:00
-- url     : https://prove2.me/theorems/88ec3529-a482-5280-959a-3e07f82ac2b9
-- title:
--   Minimum deletion weight for aligning orders via a maximum-weight increasing subsequence
-- statement:
--   Given distinct shared variables in the first order and their ranks in the second order, the minimum weight discarded to make the orders agree equals total weight minus the maximum weight of a common subsequence. The common subsequence corresponds to strictly increasing ranks.
-- source:
--   TradeCatLabs P08 2026, revision d537951f10171dc0390d68317485d3b2b7b284ad, history/P08.jsonl line 145; prompt: 若固定不同变量有不同非负代价

import Definitions.hex_65.hex_5e.Def_WeightedOrderAlignment

theorem WeightedOrderAlignment.optimal_discard_complement (xs : List (Nat × Nat)) : WeightedOrderAlignment.minimumDiscardedWeight xs + WeightedOrderAlignment.maximumCommonSubsequenceWeight xs = WeightedOrderAlignment.totalWeight xs ∧ WeightedOrderAlignment.Feasible 0 xs (WeightedOrderAlignment.maximumCommonSubsequenceWeight xs) ∧ ∀ v, WeightedOrderAlignment.Feasible 0 xs v → v ≤ WeightedOrderAlignment.maximumCommonSubsequenceWeight xs := by sorry
