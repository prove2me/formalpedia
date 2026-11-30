-- Prove2me | Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
-- name    : IsCadlag.norm_sq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:25:49.516169+00:00
-- url     : https://prove2.me/theorems/cdc6bb5f-280c-4d27-b3ae-7c5a9e8c5c10
-- title:
--   Is Cadlag: norm sq
-- statement:
--   The source theorem `IsCadlag.norm_sq` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L133-L135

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

theorem IsCadlag.norm_sq {κ F : Type*} [TopologicalSpace κ] [NormedAddCommGroup F] [Preorder κ]
    {f : κ → F} (hf : IsCadlag f) : IsCadlag (fun i ↦ ‖f i‖ ^ 2) := by sorry
