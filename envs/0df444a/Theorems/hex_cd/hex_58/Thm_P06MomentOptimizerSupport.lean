-- Prove2me | Theorems.hex_cd.hex_58.Thm_P06MomentOptimizerSupport
-- name    : P06MomentOptimizerSupport
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T01:18:21.435959+00:00
-- url     : https://prove2.me/theorems/cd582514-87ee-5c98-9015-954b843163ce
-- title:
--   Optimal moment densities with strictly nested supports as budget increases
-- statement:
--   For every positive integer m and complementary budgets 0 ≤ κ₂ < κ₁ ≤ 1, there are optimal feasible densities f₁ and f₂ on [-1,1] for budgets 2(1−κ₁) and 2(1−κ₂), respectively, such that the nonzero set of f₁ on the interval is a proper subset of that of f₂. Each density is bounded in absolute value by one, has all moments below order m equal to zero, and maximizes the absolute m-th moment. The result concerns this normalized continuous auxiliary model.
-- source:
--   P06-11 continuous moment support-nesting event, 2026-12-12 21:08 UTC, normalized to H=M=1.

import Definitions.hex_03.hex_60.Def_P06OptimizerSupport

theorem P06MomentOptimizerSupport (m : ℕ) (hm : 1 ≤ m) (κ₁ κ₂ : ℝ)
    (hk₂ : 0 ≤ κ₂) (hk : κ₂ < κ₁) (hk₁ : κ₁ ≤ 1) :
    ∃ f₁ f₂ : ℝ → ℝ,
      P06OptimizerSupport.Feasible m κ₁ f₁ ∧
      P06OptimizerSupport.Feasible m κ₂ f₂ ∧
      (∀ f, P06OptimizerSupport.Feasible m κ₁ f →
        |P06OptimizerSupport.moment f m| ≤ P06OptimizerSupport.moment f₁ m) ∧
      (∀ f, P06OptimizerSupport.Feasible m κ₂ f →
        |P06OptimizerSupport.moment f m| ≤ P06OptimizerSupport.moment f₂ m) ∧
      ({x | x ∈ Set.Icc (-1 : ℝ) 1 ∧ f₁ x ≠ 0} : Set ℝ) ⊂
        {x | x ∈ Set.Icc (-1 : ℝ) 1 ∧ f₂ x ≠ 0} := by sorry
