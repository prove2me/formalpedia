-- Prove2me | Theorems.hex_5d.hex_e7.Thm_Tendsto_convexTail
-- name    : Tendsto_convexTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:55.811741+00:00
-- url     : https://prove2.me/theorems/5de753b5-2023-4737-9794-83bb35f660a8
-- title:
--   Tendsto convex Tail
-- statement:
--   The source theorem `Tendsto_convexTail` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L375-L379

import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000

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
theorem Tendsto_convexTail {x : ℕ → E} {xlim : E} (hx : Tendsto x atTop (𝓝 xlim)) :
    ∀ y ∈ convexTail x, Tendsto y atTop (𝓝 xlim) := by sorry
