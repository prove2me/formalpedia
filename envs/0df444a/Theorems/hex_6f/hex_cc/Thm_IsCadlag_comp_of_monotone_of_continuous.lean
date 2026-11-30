-- Prove2me | Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
-- name    : IsCadlag.comp_of_monotone_of_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:21:16.868048+00:00
-- url     : https://prove2.me/theorems/6fccb56a-6854-5526-b211-848a0ad9e5dc
-- title:
--   Is Cadlag: comp of monotone of continuous
-- statement:
--   The composition of a càdlàg function with a monotone continuous function is càdlàg.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L137-L158

import Definitions.hex_17.hex_66.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F001
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact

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

section Jump

end Jump

theorem IsCadlag.comp_of_monotone_of_continuous {κ : Type*} [LinearOrder ι] [OrderTopology ι]
    [PartialOrder κ] [TopologicalSpace κ] [TopologicalSpace E]
    {f : κ → E} (hf : IsCadlag f) {ψ : ι → κ} (hψ : Monotone ψ) (hψc : Continuous ψ) :
    IsCadlag (f ∘ ψ) := by sorry
