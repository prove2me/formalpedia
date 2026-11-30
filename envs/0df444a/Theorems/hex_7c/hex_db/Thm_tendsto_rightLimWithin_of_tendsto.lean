-- Prove2me | Theorems.hex_7c.hex_db.Thm_tendsto_rightLimWithin_of_tendsto
-- name    : tendsto_rightLimWithin_of_tendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:07:37.786262+00:00
-- url     : https://prove2.me/theorems/7cdb699b-9ddc-4a08-aed5-25d882ebcf6b
-- title:
--   tendsto right Lim Within of tendsto
-- statement:
--   The source theorem `tendsto_rightLimWithin_of_tendsto` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L169-L172

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Left and right limits within a set
-/


open Set Filter

open Topology



variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/

/-! ### Basic characterisations of the within left/right limit -/

theorem tendsto_rightLimWithin_of_tendsto [TopologicalSpace α] [OrderTopology α]
    {f : α → β} {s : Set α} {a : α} (h : ∃ y, Tendsto f (𝓝[Ioi a ∩ s] a) (𝓝 y)) :
    Tendsto f (𝓝[Ioi a ∩ s] a) (𝓝 (rightLimWithin f s a)) := by sorry
