-- Prove2me | Theorems.hex_83.hex_56.Thm_Prove2MeGrowingRectanglePartitions_uniform_asymptotic
-- name    : Prove2MeGrowingRectanglePartitions.uniform_asymptotic
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:37:25.318314+00:00
-- url     : https://prove2.me/theorems/8356517e-c884-51d7-993b-6034f06c805f
-- title:
--   The count has the sharp leading constant uniformly in width
-- statement:
--   For every ε>0 there exists H≥2 such that for all h≥H and w≥h, the ratio of log p(h,w) to √(hw log min(h,(hw)^(1/4))) differs by less than ε from π√(2/3). [Original source](https://arxiv.org/pdf/2608.08762#page=16) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/rectangle-partition-asymptotics/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/rectangle-partition-asymptotics/LEAN.md)
-- source:
--   Gajdzica and Zakarczemny, Remark 5.9, https://arxiv.org/pdf/2608.08762#page=16

import Definitions.hex_49.hex_47.Def_Prove2MeGrowingRectanglePartitions

open Prove2MeGrowingRectanglePartitions

open scoped BigOperators

theorem Prove2MeGrowingRectanglePartitions.uniform_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 2 ≤ H ∧ ∀ h w : ℕ, H ≤ h → h ≤ w →
      |Real.log (rectangleCount h w : ℝ) / scale h w -
        Real.pi*Real.sqrt (2/3)| < ε := by sorry
