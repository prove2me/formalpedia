-- Prove2me | Theorems.hex_af.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_chart_at_9dc6b42b8605
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_chart_at_9dc6b42b8605
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:05.324827+00:00
-- url     : https://prove2.me/theorems/af965172-4189-5825-aec9-c153e2f75235
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj exists chart at 9dc6b42b8605: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj exists chart at
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj exists chart at 9dc6b42b8605 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj exists chart at 9dc6b42b8605 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L208-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L208-L216

import Mathlib
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockOldPartSurj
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_chart_at_9dc6b42b8605 {y : (Σ k, ι k) → Ω} {x : (Σ k, ι k) → ℂ} (hx : x ∈ mcPts (mCoordIdeal y)) :
    ∃ c : ∀ k, ι k, (∀ k, x ⟨k, c k⟩ ≠ 0) ∧ ∀ k, y ⟨k, c k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockOldPartSurj».«exists_chart_at» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_exists_chart_at_9dc6b42b8605
