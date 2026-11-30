-- Prove2me | Theorems.hex_73.hex_14.Thm_denseEnum_mem_mesh
-- name    : denseEnum_mem_mesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:31:11.377859+00:00
-- url     : https://prove2.me/theorems/73144254-9687-51dd-94c6-165b5e450fe7
-- title:
--   dense Enum mem mesh
-- statement:
--   The source theorem `denseEnum_mem_mesh` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L161-L166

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

theorem denseEnum_mem_mesh (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {k n : ℕ} (hkn : k < n) :
    denseEnum ι k ∈ mesh ι n := by sorry
