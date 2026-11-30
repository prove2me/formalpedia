-- Prove2me | Theorems.hex_cf.hex_8c.Thm_stronglyAdapted_predictableSeqStep
-- name    : stronglyAdapted_predictableSeqStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:59:41.649654+00:00
-- url     : https://prove2.me/theorems/cf8c56b0-8e3d-41ec-a1d2-28179bd5119b
-- title:
--   strongly Adapted predictable Seq Step
-- statement:
--   The source theorem `stronglyAdapted_predictableSeqStep` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1198-L1209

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

theorem stronglyAdapted_predictableSeqStep {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (S : ι → Ω → ℝ)
    (𝓕 : Filtration ι mΩ) (n : ℕ) :
    StronglyAdapted 𝓕 (predictableSeqStep P S 𝓕 n) := by sorry
