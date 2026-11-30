-- Prove2me | Theorems.hex_bd.hex_3e.Thm_exists_mem_denseSet_Ico
-- name    : exists_mem_denseSet_Ico
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:23.369384+00:00
-- url     : https://prove2.me/theorems/bd3e5d9c-60c6-4d65-9b67-4cd79dd29fe3
-- title:
--   exists mem dense Set Ico
-- statement:
--   Between two times `a < b` there is a point `d` of the dense set with `a ≤ d < b`: a point of
--   the open interval `(a, b)` if that interval is nonempty, and `a` itself otherwise since `a` is
--   then isolated from the right.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L128-L138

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

theorem exists_mem_denseSet_Ico {ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {a b : ι} (hab : a < b) :
    ∃ d ∈ denseSet ι, a ≤ d ∧ d < b := by sorry
