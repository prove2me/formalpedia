-- Prove2me | Theorems.hex_48.hex_e0.Thm_AdaptiveRefresh_Main_Reduction_birthSampler_uniform_budgets
-- name    : AdaptiveRefresh.Main.Reduction.birthSampler_uniform_budgets
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-12T23:43:14.992121+00:00
-- url     : https://prove2.me/theorems/48e0e7b5-ddbc-51e2-9495-0ea3a94a7f3a
-- title:
--   Uniform resource bounds for an additive child of an expander phase
-- statement:
--   Use the global capacity to choose the additive sampler strength and failure parameter. If the child capacity is bounded by a fixed power of the global capacity, its output size is linear in the vertex count and its initialization work is linear in the child input length plus the vertex count, up to the displayed logarithmic and accuracy factors. The cumulative update cost has the same factors and is linear in the number of child updates.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_92.hex_dd.Def_AdaptiveRefresh_Main_ExpanderCapacityBits
import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds
set_option autoImplicit false
open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.Reduction.birthSampler_uniform_budgets (K d : ℕ) (c : ℝ) :
    ∃ Csize Cwork : ℝ, 0 < Csize ∧ 0 < Cwork ∧
      ∀ n globalM birthM j : ℕ, max 2 birthM ≤ (max 2 globalM)^d →
        ∀ η : ℝ, 0 < η →
        let b := capacityBits (max 2 globalM)
        let B := sampledTransferBounds (K*b^2) ((b : ℝ)*c)
        sizeBudget B n birthM η ≤ Csize*n*logCapacity globalM^4*η⁻¹^2 ∧
        initBudget B n birthM η ≤ Cwork*(n+birthM+1)*logCapacity globalM^8*η⁻¹^4 ∧
        updateBudget B birthM j η ≤ Cwork*(j+1)*logCapacity globalM^8*η⁻¹^4 := by sorry
