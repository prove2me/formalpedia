-- Prove2me | Theorems.hex_73.hex_fd.Thm_Antitone_continuousWithinAt_iff_leftLimWithin_eq_rightLimWithin
-- name    : Antitone.continuousWithinAt_iff_leftLimWithin_eq_rightLimWithin
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T01:44:55.863145+00:00
-- url     : https://prove2.me/theorems/73fdb1c3-636e-45fd-968a-238a11f91f77
-- title:
--   Antitone: continuous Within At iff left Lim Within eq right Lim Within
-- statement:
--   An antitone function is continuous within `s` at `x` if and only if its within left and right
--   limits coincide.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LeftLimWithin.lean#L630-L634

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

section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/

/-! ### Basic characterisations of the within left/right limit -/

/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

/-! ### Behaviour at infinity -/

end

open Function

namespace Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf

variable [TopologicalSpace α] [OrderTopology α]

end Monotone

open Antitone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Antitone f) {s : Set α} {x y : α}
include hf

variable [TopologicalSpace α] [OrderTopology α]

theorem Antitone.continuousWithinAt_iff_leftLimWithin_eq_rightLimWithin :
    ContinuousWithinAt f s x ↔ leftLimWithin f s x = rightLimWithin f s x := by sorry
