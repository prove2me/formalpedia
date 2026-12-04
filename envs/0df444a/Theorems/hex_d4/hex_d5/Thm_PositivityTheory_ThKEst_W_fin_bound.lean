-- Prove2me | Theorems.hex_d4.hex_d5.Thm_PositivityTheory_ThKEst_W_fin_bound
-- name    : PositivityTheory.ThKEst.W.fin_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:13:36.552255+00:00
-- url     : https://prove2.me/theorems/d4d5e85f-3a41-5302-a4d9-3a864904490b
-- title:
--   W: fin bound
-- statement:
--   The W construction uses the fin bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FinBound.lean#L78-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FinBound.lean#L78-L105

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

theorem PositivityTheory.ThKEst.W.fin_bound {G H : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace H] (ν : Measure G) [ν.IsAddHaarMeasure] (χ : H → G → ℂ) (hn : ∀ y u, ‖χ y u‖ = 1)
    (ha : ∀ y u u', χ y (u + u') = χ y u * χ y u')
    (hd : ∀ U ∈ 𝓝 (0 : G), ∃ K, IsCompact K ∧ ∀ y, (∀ u ∈ U, χ y u = 1) → y ∈ K) {φ₁ φ₂ : G → ℂ} (h₁ : φ₁ ∈ SB G)
    (h₂ : φ₂ ∈ SB G) : ∃ (C : ℝ) (K : Set (G × H)), IsCompact K ∧ ∀ x y,
      ‖∫ u, χ y u * φ₁ (u + x) * (starRingEnd ℂ) (φ₂ u) ∂ν‖ ≤ C ∧
      (∫ u, χ y u * φ₁ (u + x) * (starRingEnd ℂ) (φ₂ u) ∂ν ≠ 0 → (x, y) ∈ K) := by sorry
