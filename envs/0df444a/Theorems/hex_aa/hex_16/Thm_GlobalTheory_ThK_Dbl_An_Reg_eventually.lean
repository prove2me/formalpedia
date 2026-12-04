-- Prove2me | Theorems.hex_aa.hex_16.Thm_GlobalTheory_ThK_Dbl_An_Reg_eventually
-- name    : GlobalTheory.ThK.Dbl.An.Reg.eventually
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:59:45.291135+00:00
-- url     : https://prove2.me/theorems/aa1676c4-a7e8-559b-bfae-f6dda2741122
-- title:
--   Reg: eventually
-- statement:
--   The Reg construction uses the eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L90-L92

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
variable [TopologicalSpace X] {g g' : ℂ → X → ℂ} {S S' : Set ℂ} {s₀ : ℂ}

theorem GlobalTheory.ThK.Dbl.An.Reg.eventually (a : Reg h g s₀) : ∀ᶠ s in 𝓝 s₀, Reg h g s := by sorry
