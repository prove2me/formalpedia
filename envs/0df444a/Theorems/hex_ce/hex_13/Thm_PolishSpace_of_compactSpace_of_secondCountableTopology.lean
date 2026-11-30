-- Prove2me | Theorems.hex_ce.hex_13.Thm_PolishSpace_of_compactSpace_of_secondCountableTopology
-- name    : PolishSpace.of_compactSpace_of_secondCountableTopology
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:13:33.630721+00:00
-- url     : https://prove2.me/theorems/ce13624e-185a-44ba-9582-55759219e1fc
-- title:
--   Polish Space: of compact Space of second Countable Topology
-- statement:
--   A compact Hausdorff second-countable space is Polish: it is metrizable by Urysohn's
--   metrization theorem, and a compact metric space is complete.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L28-L33

import Definitions.hex_20.hex_39.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

theorem PolishSpace.of_compactSpace_of_secondCountableTopology {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] : PolishSpace X := by sorry
