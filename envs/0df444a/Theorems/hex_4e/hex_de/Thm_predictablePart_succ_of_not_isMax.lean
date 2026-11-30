-- Prove2me | Theorems.hex_4e.hex_de.Thm_predictablePart_succ_of_not_isMax
-- name    : predictablePart_succ_of_not_isMax
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:51:14.999889+00:00
-- url     : https://prove2.me/theorems/4edea439-93c5-4ccd-aa74-8955696b0230
-- title:
--   predictable Part succ of not is Max
-- statement:
--   The source theorem `predictablePart_succ_of_not_isMax` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L338-L347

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

theorem predictablePart_succ_of_not_isMax {ι Ω E : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) {j : ι}
    (hj : ¬ IsMax j) :
    predictablePart S 𝓕 P (succ j) = predictablePart S 𝓕 P j + P[S (succ j) - S j | 𝓕 j] := by sorry
