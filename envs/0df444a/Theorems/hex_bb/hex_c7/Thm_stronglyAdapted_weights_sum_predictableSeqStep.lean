-- Prove2me | Theorems.hex_bb.hex_c7.Thm_stronglyAdapted_weights_sum_predictableSeqStep
-- name    : stronglyAdapted_weights_sum_predictableSeqStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:58:51.884746+00:00
-- url     : https://prove2.me/theorems/bbc75f20-405c-4309-83f4-c3facc069f5c
-- title:
--   strongly Adapted weights sum predictable Seq Step
-- statement:
--   Finite linear combinations of the mesh step-extensions of the discrete predictable parts are
--   strongly adapted.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1211-L1220

import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

section Estimate

section equation5

end equation5

end Estimate

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.

theorem stronglyAdapted_weights_sum_predictableSeqStep {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (S : ι → Ω → ℝ)
    (𝓕 : Filtration ι mΩ) (w : ℕ →₀ ℝ) :
    StronglyAdapted 𝓕 (w.sum fun m r ↦ r • predictableSeqStep P S 𝓕 m) := by sorry
