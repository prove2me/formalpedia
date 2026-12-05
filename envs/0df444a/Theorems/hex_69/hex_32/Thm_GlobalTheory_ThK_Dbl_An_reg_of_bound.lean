-- Prove2me | Theorems.hex_69.hex_32.Thm_GlobalTheory_ThK_Dbl_An_reg_of_bound
-- name    : GlobalTheory.ThK.Dbl.An.reg_of_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:41:09.111079+00:00
-- url     : https://prove2.me/theorems/6932c8a1-8b6a-5c34-82af-1cc2b48ff05e
-- title:
--   An: reg of bound
-- statement:
--   The An construction uses the reg of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L113-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L113-L127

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

theorem GlobalTheory.ThK.Dbl.An.reg_of_bound (hh : Continuous h) (hS : S ∈ 𝓝 s₀) (hd : ∀ x, DifferentiableOn ℂ (g · x) S) (hc : ∀ s ∈ S, Continuous (g s))
    (hg : ∃ (C : ℝ) (N : ℕ), ∀ s ∈ S, ∀ x, ‖g s x‖ ≤ C * h x ^ N) : Reg h g s₀ := by sorry
