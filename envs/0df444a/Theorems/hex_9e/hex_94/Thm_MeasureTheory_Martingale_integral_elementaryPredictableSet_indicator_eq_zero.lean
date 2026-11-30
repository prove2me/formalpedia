-- Prove2me | Theorems.hex_9e.hex_94.Thm_MeasureTheory_Martingale_integral_elementaryPredictableSet_indicator_eq_zero
-- name    : MeasureTheory.Martingale.integral_elementaryPredictableSet_indicator_eq_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:43:34.060769+00:00
-- url     : https://prove2.me/theorems/9e948885-7b7c-4f19-ac6f-4ec1cc345ea6
-- title:
--   Measure Theory Martingale: integral elementary Predictable Set indicator eq zero
-- statement:
--   The source theorem `MeasureTheory.Martingale.integral_elementaryPredictableSet_indicator_eq_zero` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L57-L70

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Definitions.hex_dc.hex_da.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F008
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Notation

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/


open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

/-! ### Martingales and submartingales are quasimartingales -/

theorem MeasureTheory.Martingale.integral_elementaryPredictableSet_indicator_eq_zero
    [SigmaFiniteFiltration μ 𝓕] (hX : Martingale X 𝓕 μ) (S : ElementaryPredictableSet 𝓕) (t : ι) :
    μ[(S.indicator (1 : ℝ) ● X) t] = 0 := by sorry
