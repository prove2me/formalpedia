-- Prove2me | Theorems.hex_8b.hex_6a.Thm_ProbabilityTheory_stoppedAtNorm_le_add_jump
-- name    : ProbabilityTheory.stoppedAtNorm_le_add_jump
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:09:31.54512+00:00
-- url     : https://prove2.me/theorems/8b6a5c7b-ecdd-45c3-acd2-bacb0f47e2e4
-- title:
--   Probability Theory: stopped At Norm le add jump
-- statement:
--   The source theorem `ProbabilityTheory.stoppedAtNorm_le_add_jump` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalizingLeastGE.lean#L107-L164

import Definitions.hex_52.hex_d7.Def_BrownianMotion_StochasticIntegral_Jump_F000
import Definitions.hex_f7.hex_07.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F001
import Definitions.hex_10.hex_09.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F002

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Yongxi Lin
-/


open MeasureTheory Function
open scoped Topology

open ProbabilityTheory

variable {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem ProbabilityTheory.stoppedAtNorm_le_add_jump
    {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    {X : ι → Ω → E} (h_cadlag : ∀ ω, IsCadlag (X · ω)) (t : ι) (ω : Ω) {n : ℝ} (hn : 0 ≤ n) :
    ‖stoppedAtNorm X n t ω‖ ≤ n + ‖Δ (X · ω) (leastGE (fun i ω ↦ ‖X i ω‖) n ω).untopA‖ := by sorry
