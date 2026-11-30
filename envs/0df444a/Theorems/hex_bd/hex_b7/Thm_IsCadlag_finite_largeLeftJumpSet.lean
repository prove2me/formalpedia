-- Prove2me | Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
-- name    : IsCadlag.finite_largeLeftJumpSet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:21:07.442876+00:00
-- url     : https://prove2.me/theorems/bdb7a588-9468-4530-9751-62d6543b4ee6
-- title:
--   Is Cadlag: finite large Left Jump Set
-- statement:
--   If `ι` is a compact space, then a càdlàg function has only finitely many large jumps.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L114-L119

import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]

theorem IsCadlag.finite_largeLeftJumpSet [LinearOrder ι] [OrderTopology ι] [CompactSpace ι]
    [UniformSpace E] {f : ι → E} (hf : IsCadlag f) {v : Set (E × E)} (hv : v ∈ uniformity E) :
    (largeLeftJumpSet f v).Finite := by sorry
