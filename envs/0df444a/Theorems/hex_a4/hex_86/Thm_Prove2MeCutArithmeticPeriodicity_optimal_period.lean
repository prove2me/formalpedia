-- Prove2me | Theorems.hex_a4.hex_86.Thm_Prove2MeCutArithmeticPeriodicity_optimal_period
-- name    : Prove2MeCutArithmeticPeriodicity.optimal_period
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:16.459384+00:00
-- url     : https://prove2.me/theorems/a486d1ea-35e7-5bf0-bc5f-d3f4a5e6ef1d
-- title:
--   Least eventual period and earliest start
-- statement:
--   The positive pile sequence has least positive eventual additive period 12. Period 12 uses additive increment 8 and can start at pile 7, which is its earliest positive start. [Original source](https://arxiv.org/abs/1803.02621) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cut-arithmetic-periodicity/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cut-arithmetic-periodicity/README.md)
-- source:
--   Dailly–Duchêne–Larsson–Paris, §3.3 and Open Problem 4, https://arxiv.org/abs/1803.02621

import Definitions.hex_e2.hex_4b.Def_Prove2MeCutArithmeticPeriodicity

open Prove2MeCutArithmeticPeriodicity

open scoped BigOperators

theorem Prove2MeCutArithmeticPeriodicity.optimal_period :
    ArithmeticFrom sequence 7 12 8 ∧
    (∀ start p s : ℕ, 0 < p → ArithmeticFrom sequence start p s → 12 ≤ p) ∧
    (∀ start s : ℕ, 1 ≤ start → ArithmeticFrom sequence start 12 s → 7 ≤ start ∧ s=8) := by sorry
