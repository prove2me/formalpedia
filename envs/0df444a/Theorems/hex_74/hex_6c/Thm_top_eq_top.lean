-- Prove2me | Theorems.hex_74.hex_6c.Thm_top_eq_top
-- name    : top_eq_top
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:07:58.646243+00:00
-- url     : https://prove2.me/theorems/746c61fd-fe8d-456d-b941-ca6207651470
-- title:
--   top eq top
-- statement:
--   The source theorem `top_eq_top` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L188-L191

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
theorem top_eq_top (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] (n : ℕ) : (⊤ : mesh ι n) =
    (⊤ : ι) := by sorry
