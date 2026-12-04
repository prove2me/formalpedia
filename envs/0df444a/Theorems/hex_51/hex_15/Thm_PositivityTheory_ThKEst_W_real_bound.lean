-- Prove2me | Theorems.hex_51.hex_15.Thm_PositivityTheory_ThKEst_W_real_bound
-- name    : PositivityTheory.ThKEst.W.real_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:02:03.554405+00:00
-- url     : https://prove2.me/theorems/51156b15-fca2-5bb4-a91d-31a758a61e22
-- title:
--   W: real bound
-- statement:
--   The W construction uses the real bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FinBound.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FinBound.lean#L9-L59

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_0c.hex_2a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FinBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.WeilM
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.W

theorem PositivityTheory.ThKEst.W.real_bound (h : CoefReal) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (β : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (hβ : ∀ y, β y = 0 → y = 0) :
    ∃ ν : Measure Y, ν.IsAddHaarMeasure ∧ ∀ N : ℕ, ∃ p : Seminorm ℂ (SchwartzMap Y ℂ), Continuous p ∧
      ∀ (f₁ f₂ : SchwartzMap Y ℂ) (x y : Y), ‖∫ u, Complex.exp (2 * Real.pi * Complex.I * (β y u : ℝ)) * f₁ (u + x) *
        (starRingEnd ℂ) (f₂ u) ∂ν‖ * (1 + ‖x‖ + ‖y‖) ^ N ≤ p f₁ * p f₂ := by sorry
