-- Prove2me | Theorems.hex_60.hex_c3.Thm_predictableSeqStep_apply_of_mem
-- name    : predictableSeqStep_apply_of_mem
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:51:34.089957+00:00
-- url     : https://prove2.me/theorems/60c35c84-0199-4b03-bfa8-b67e3b655c27
-- title:
--   predictable Seq Step apply of mem
-- statement:
--   On the half-open mesh interval `(pred u, u]`, the step extension of the discrete predictable
--   part takes the value of the discrete predictable part at `u`.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1222-L1236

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

theorem predictableSeqStep_apply_of_mem {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {n : ℕ} {t : ι}
    {u : mesh ι n} (ht : t ∈ meshPredIoc n u) :
    predictableSeqStep P S 𝓕 n t
      = predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P u := by sorry
