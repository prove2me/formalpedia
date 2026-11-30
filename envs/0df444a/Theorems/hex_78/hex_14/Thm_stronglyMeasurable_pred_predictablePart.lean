-- Prove2me | Theorems.hex_78.hex_14.Thm_stronglyMeasurable_pred_predictablePart
-- name    : stronglyMeasurable_pred_predictablePart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:58:58.760849+00:00
-- url     : https://prove2.me/theorems/78147e97-13d6-5f12-854f-01228fd14613
-- title:
--   strongly Measurable pred predictable Part
-- statement:
--   At time `t`, the predictable part is strongly measurable with respect to the previous
--   σ-algebra.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L603-L611

import Definitions.hex_ef.hex_b4.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F005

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

theorem stronglyMeasurable_pred_predictablePart {ι Ω E : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [PredOrder ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω) (t : ι) :
    StronglyMeasurable[𝓕 (pred t)] (predictablePart S 𝓕 P t) := by sorry
