-- Prove2me | Theorems.hex_73.hex_d2.Thm_GlobalTheory_ThK_Dbl_An_Reg_remove
-- name    : GlobalTheory.ThK.Dbl.An.Reg.remove
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:03:11.450083+00:00
-- url     : https://prove2.me/theorems/73d20f55-9f53-5b08-b36e-4066d41bd9ec
-- title:
--   Reg: remove
-- statement:
--   The Reg construction uses the remove property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L139-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L139-L158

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

theorem GlobalTheory.ThK.Dbl.An.Reg.remove (h1 : ∀ x, 1 ≤ h x) {k : ℕ} (a : Reg h g' s₀) (e : ∀ᶠ s in 𝓝[≠] s₀, ∀ x, g' s x = (s - s₀) ^ k * g s x)
    (hS : S ∈ 𝓝 s₀) (hd : ∀ x, DifferentiableOn ℂ (g · x) S) : Reg h g s₀ := by sorry
