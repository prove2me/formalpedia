-- Prove2me | Theorems.hex_85.hex_e5.Thm_top_mem_mesh
-- name    : top_mem_mesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:08:11.076132+00:00
-- url     : https://prove2.me/theorems/85e5631d-d81b-4b36-b52b-f34d05712f5d
-- title:
--   top mem mesh
-- statement:
--   The source theorem `top_mem_mesh` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L172-L174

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

theorem top_mem_mesh (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] (n : ℕ) :
    (⊤ : ι) ∈ mesh ι n := by sorry
