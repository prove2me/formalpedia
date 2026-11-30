-- Prove2me | Theorems.hex_be.hex_74.Thm_predictablePart_eq_zero_of_martingale
-- name    : predictablePart_eq_zero_of_martingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:51:41.387814+00:00
-- url     : https://prove2.me/theorems/be741806-7b37-4502-9caf-a6b9c462aff3
-- title:
--   predictable Part eq zero of martingale
-- statement:
--   The source theorem `predictablePart_eq_zero_of_martingale` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L255-L264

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

theorem predictablePart_eq_zero_of_martingale {ι Ω E : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} (hS : Martingale S 𝓕 P)
    (t : ι) :
    predictablePart S 𝓕 P t =ᵐ[P] 0 := by sorry
