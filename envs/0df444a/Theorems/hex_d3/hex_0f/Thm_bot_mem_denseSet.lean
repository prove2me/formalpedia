-- Prove2me | Theorems.hex_d3.hex_0f.Thm_bot_mem_denseSet
-- name    : bot_mem_denseSet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:23:31.264793+00:00
-- url     : https://prove2.me/theorems/d30f7393-1f5e-43cf-aed8-39740d446995
-- title:
--   bot mem dense Set
-- statement:
--   The source theorem `bot_mem_denseSet` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L112-L113

import Definitions.hex_20.hex_a2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

theorem bot_mem_denseSet (ι : Type*) [Preorder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] : ⊥ ∈ denseSet ι := by sorry
