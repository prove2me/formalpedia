-- Prove2me | Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
-- name    : IsCadlag.not_accPt_largeLeftJumpSet_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:25:41.276811+00:00
-- url     : https://prove2.me/theorems/6b6e4563-89e5-48d8-b7c0-7591770f9525
-- title:
--   Is Cadlag: not acc Pt large Left Jump Set
-- statement:
--   The source theorem `IsCadlag.not_accPt_largeLeftJumpSet` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L55-L112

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

theorem IsCadlag.not_accPt_largeLeftJumpSet_BM8fd8dc52 [LinearOrder ι] [OrderTopology ι] [UniformSpace E]
    {f : ι → E} (hf : IsCadlag f) {v : Set (E × E)} (hv : v ∈ uniformity E) (t : ι) :
    ¬ AccPt t (𝓟 (largeLeftJumpSet f v)) := by sorry
