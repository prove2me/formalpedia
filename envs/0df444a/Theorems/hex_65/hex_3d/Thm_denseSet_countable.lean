-- Prove2me | Theorems.hex_65.hex_3d.Thm_denseSet_countable
-- name    : denseSet_countable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:31:56.398821+00:00
-- url     : https://prove2.me/theorems/653dc3eb-f198-4421-9811-38d5b5f261bc
-- title:
--   dense Set countable
-- statement:
--   The source theorem `denseSet_countable` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L102-L106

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

theorem denseSet_countable (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] :
    (denseSet ι).Countable := by sorry
