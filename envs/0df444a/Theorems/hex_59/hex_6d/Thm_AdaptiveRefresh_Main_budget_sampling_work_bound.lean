-- Prove2me | Theorems.hex_59.hex_6d.Thm_AdaptiveRefresh_Main_budget_sampling_work_bound
-- name    : AdaptiveRefresh.Main.budget_sampling_work_bound
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T18:22:46.028978+00:00
-- url     : https://prove2.me/theorems/596d70c4-3a91-5033-a255-b67787edcfc9
-- title:
--   Work allowance for one sampled refresh
-- statement:
--   For capacity $m$, sampling parameter $K$, tail allowance $a$, maximum degree $\Delta>0$, and accuracy $0<\eta\leq 1/2$, the instruction allowance for a refresh is at most $$108(80000K+2a+1)\,\mathrm{logCapacity}(m)^3\eta^{-2}.$$ The allowance charges the sampler per selected edge up to the threshold in the statement.

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open AdaptiveRefresh.Main

theorem AdaptiveRefresh.Main.budget_sampling_work_bound (m K a : ℕ) (η Δ : ℝ)
    (hη : 0 < η) (hu : η ≤ 1/2) (hd : 0 < Δ) :
    let p := budgetSamplingRate K m η Δ
    let threshold := ⌈2 * p * Δ⌉₊ + a*((max 2 m).log2+1)
    (((18 + 18 * (m.log2+1)) * threshold : ℕ) : ℝ) ≤
      (108 * (80000 * K + 2*a + 1) : ℝ) * logCapacity m ^ 3 * η⁻¹ ^ 2 := by sorry
