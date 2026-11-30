-- Prove2me | Theorems.hex_96.hex_ed.Thm_martingalePart_add_predictablePart
-- name    : martingalePart_add_predictablePart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:39:22.37774+00:00
-- url     : https://prove2.me/theorems/96ed6043-e757-4faf-9441-40d3b7b840a9
-- title:
--   martingale Part add predictable Part
-- statement:
--   The source theorem `martingalePart_add_predictablePart` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L378-L383

import Definitions.hex_cf.hex_0e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F006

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

@[simp]
theorem martingalePart_add_predictablePart {ι Ω E : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    martingalePart S 𝓕 P + predictablePart S 𝓕 P = S := by sorry
