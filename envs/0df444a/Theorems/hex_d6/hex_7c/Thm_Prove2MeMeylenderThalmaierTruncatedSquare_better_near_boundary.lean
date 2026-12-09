-- Prove2me | Theorems.hex_d6.hex_7c.Thm_Prove2MeMeylenderThalmaierTruncatedSquare_better_near_boundary
-- name    : Prove2MeMeylenderThalmaierTruncatedSquare.better_near_boundary
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:51.817847+00:00
-- url     : https://prove2.me/theorems/d67cec67-1701-53b8-a2d2-231edcf8b9fa
-- title:
--   The actual cover has scale one and improves the proposed trapezoid
-- statement:
--   For every 0<a<1 there is b₀<1 such that for every b in (b₀,1) with b>0, the displayed parallelogram has covering scale one and inverse ratio (2−ab)/(2−a), strictly below the inverse ratio of the source’s trapezoid. [Original source](https://arxiv.org/pdf/2603.12495v2#page=25) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/meylender-thalmaier-truncated-square/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/meylender-thalmaier-truncated-square/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/meylender-thalmaier-truncated-square/FORMALIZATION.md)
-- source:
--   Balitskiy–Mitrofanov–Polyanskii, §6.2 Conjecture 6.1 and Theorem 3.3, https://arxiv.org/pdf/2603.12495v2#page=25

import Definitions.hex_4e.hex_26.Def_Prove2MeMeylenderThalmaierTruncatedSquare

open Prove2MeMeylenderThalmaierTruncatedSquare

open scoped BigOperators

theorem Prove2MeMeylenderThalmaierTruncatedSquare.better_near_boundary (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ∃ b₀ : ℝ, b₀ < 1 ∧ ∀ b : ℝ, 0 < b → b₀ < b → b < 1 →
      coverScale a b (parallelogram a)=1 ∧
      inverseRatio a b (parallelogram a)=(2-a*b)/(2-a) ∧
      inverseRatio a b (parallelogram a) < trapezoidInverse a b := by sorry
