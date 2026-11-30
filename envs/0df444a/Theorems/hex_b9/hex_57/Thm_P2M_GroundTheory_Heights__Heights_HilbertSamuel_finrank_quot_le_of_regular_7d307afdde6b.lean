-- Prove2me | Theorems.hex_b9.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_quot_le_of_regular_7d307afdde6b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_quot_le_of_regular_7d307afdde6b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:52:10.906421+00:00
-- url     : https://prove2.me/theorems/b957e4e2-b8f6-5757-90d7-5a2383648531
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel finrank quot le of regular 7d307afdde6b: P2 M Ground Theory Heights  Heights Hilbert Samuel finrank quot le of regular 7d307afdde6b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel finrank quot le of regular 7d307afdde6b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel finrank quot le of regular 7d307afdde6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftQuotientBound.lean#L37-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftQuotientBound.lean#L37-L70

import Mathlib
import Definitions.hex_49.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftQuotientBound
import Definitions.hex_fe.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneRegularSection
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
import Definitions.hex_08.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftQuotientBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
  {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_quot_le_of_regular_7d307afdde6b {B γ : K → ℤ} {g : Ω} [FiniteDimensional ℚ (chartLatQ y (B + γ) 1)]
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hg : g ∈ chartLatQ y γ 1)
    (hreg : ∀ s : Ω, s ∈ chartLatQ y B 1 → g * s / (∏ k, y ⟨k, c k⟩) ∈ chartLatQ y (B + γ - 1) 1 →
      s / (∏ k, y ⟨k, c k⟩) ∈ chartLatQ y (B - 1) 1) :
    Module.finrank ℚ (chartLatQ y B 1 ⧸ chartDivSec y c B) ≤
      Module.finrank ℚ (chartLatQ y (B + γ) 1 ⧸ chartDivSec y c (B + γ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«finrank_quot_le_of_regular» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_quot_le_of_regular_7d307afdde6b
