-- Prove2me | Theorems.hex_61.hex_11.Thm_tendsto_weights_sum_of_forall_lt_eq_zero
-- name    : tendsto_weights_sum_of_forall_lt_eq_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:07:39.669432+00:00
-- url     : https://prove2.me/theorems/6111825c-6bae-475e-8937-92af48f11bec
-- title:
--   tendsto weights sum of forall lt eq zero
-- statement:
--   The source theorem `tendsto_weights_sum_of_forall_lt_eq_zero` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L381-L388

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

omit [CompleteSpace E] in

theorem tendsto_weights_sum_of_forall_lt_eq_zero {x : ℕ → E} {xlim : E}
    (hx : Tendsto x atTop (𝓝 xlim)) {w : ℕ → StdSimplex ℝ ℕ}
    (hw : ∀ n, ∀ m < n, (w n).weights m = 0) :
    Tendsto (fun n ↦ (w n).weights.sum fun m r ↦ r • x m) atTop (𝓝 xlim) := by sorry
