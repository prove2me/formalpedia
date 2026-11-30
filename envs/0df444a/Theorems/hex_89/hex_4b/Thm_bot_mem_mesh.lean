-- Prove2me | Theorems.hex_89.hex_4b.Thm_bot_mem_mesh
-- name    : bot_mem_mesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:24:02.548855+00:00
-- url     : https://prove2.me/theorems/894b784e-55b3-4bb7-bcc8-18abe9ded651
-- title:
--   bot mem mesh
-- statement:
--   The source theorem `bot_mem_mesh` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L168-L170

import Definitions.hex_6e.hex_c6.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

theorem bot_mem_mesh (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] (n : ℕ) :
    (⊥ : ι) ∈ mesh ι n := by sorry
