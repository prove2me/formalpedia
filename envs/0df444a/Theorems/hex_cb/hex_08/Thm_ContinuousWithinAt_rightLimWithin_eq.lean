-- Prove2me | Theorems.hex_cb.hex_08.Thm_ContinuousWithinAt_rightLimWithin_eq
-- name    : ContinuousWithinAt.rightLimWithin_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:03.485799+00:00
-- url     : https://prove2.me/theorems/cb08d6dc-4961-56f4-a24b-5e7db28be554
-- title:
--   Continuous Within At: right Lim Within eq
-- statement:
--   The source theorem `ContinuousWithinAt.rightLimWithin_eq` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L155-L158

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

theorem ContinuousWithinAt.rightLimWithin_eq [TopologicalSpace α] [OrderTopology α] [T2Space β]
    {f : α → β} {s : Set α} {a : α} (hf : ContinuousWithinAt f (Ici a ∩ s) a) :
    rightLimWithin f s a = f a := by sorry
