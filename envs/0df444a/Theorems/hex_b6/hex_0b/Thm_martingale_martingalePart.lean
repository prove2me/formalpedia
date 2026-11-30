-- Prove2me | Theorems.hex_b6.hex_0b.Thm_martingale_martingalePart
-- name    : martingale_martingalePart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:41:21.299125+00:00
-- url     : https://prove2.me/theorems/b60bf30b-e3f9-4d76-a39c-d4a9aa51acc7
-- title:
--   martingale martingale Part
-- statement:
--   The source theorem `martingale_martingalePart` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L349-L376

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

theorem martingale_martingalePart {ι Ω E : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] [OrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) :
    Martingale (martingalePart S 𝓕 P) 𝓕 P := by sorry
