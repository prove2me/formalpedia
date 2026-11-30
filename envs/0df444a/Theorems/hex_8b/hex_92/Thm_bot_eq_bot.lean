-- Prove2me | Theorems.hex_8b.hex_92.Thm_bot_eq_bot
-- name    : bot_eq_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:23:32.10294+00:00
-- url     : https://prove2.me/theorems/8b92ac25-0787-47a8-b309-9364f6ba6933
-- title:
--   bot eq bot
-- statement:
--   The source theorem `bot_eq_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L193-L196

import Definitions.hex_65.hex_9f.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F004

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

@[simp]
theorem bot_eq_bot (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] (n : ℕ) : (⊥ : mesh ι n) =
    (⊥ : ι) := by sorry
