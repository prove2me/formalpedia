-- Prove2me | Theorems.hex_d0.hex_aa.Thm_mem_denseSet_of_nhdsGT_eq_bot
-- name    : mem_denseSet_of_nhdsGT_eq_bot
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:41:10.064499+00:00
-- url     : https://prove2.me/theorems/d0aa3d69-6c4a-5a80-9429-b6b232455d99
-- title:
--   mem dense Set of nhds GT eq bot
-- statement:
--   The source theorem `mem_denseSet_of_nhdsGT_eq_bot` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L118-L121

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

theorem mem_denseSet_of_nhdsGT_eq_bot {ι : Type*} [Preorder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] {t : ι} (ht : 𝓝[>] t = ⊥) :
    t ∈ denseSet ι := by sorry
