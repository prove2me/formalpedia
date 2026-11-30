-- Prove2me | Theorems.hex_5e.hex_77.Thm_ProbabilityTheory_stoppedAtNorm_of_nonpos
-- name    : ProbabilityTheory.stoppedAtNorm_of_nonpos
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:09:31.21175+00:00
-- url     : https://prove2.me/theorems/5e778808-9642-40e6-abb7-4528ba94f75f
-- title:
--   Probability Theory: stopped At Norm of nonpos
-- statement:
--   The source theorem `ProbabilityTheory.stoppedAtNorm_of_nonpos` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalizingLeastGE.lean#L77-L93

import Definitions.hex_f7.hex_07.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F001

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Yongxi Lin
-/


open MeasureTheory Function
open scoped Topology

open ProbabilityTheory

variable {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

@[simp]
theorem ProbabilityTheory.stoppedAtNorm_of_nonpos {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    (X : ι → Ω → E) {r : ℝ} (hr : r ≤ 0) :
    stoppedAtNorm X r = fun _ _ ↦ 0 := by sorry
