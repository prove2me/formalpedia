-- Prove2me | Theorems.hex_a6.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_chart_aa5e2e546c8a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_chart_aa5e2e546c8a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:24:17.442467+00:00
-- url     : https://prove2.me/theorems/a6da6651-d208-5fb6-9448-05bbc724c883
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational exists chart aa5e2e546c8a: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational exists chart aa5e2e546c8a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational exists chart aa5e2e546c8a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Heightsirational exists chart aa5e2e546c8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerHeightsirational.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerHeightsirational.lean#L81-L89

import Mathlib
import Definitions.hex_62.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerHeightsirational
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_88.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNefGeneric
import Definitions.hex_01.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerHeightsirational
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerHeightsirational
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_chart_aa5e2e546c8a {y : (Σ k, ι k) → Ω} {d : ℕ} (hV : IsArithVar (mCoordIdeal y) d) :
    ∃ c : ∀ k, ι k, ∀ k, y ⟨k, c k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerHeightsirational».«exists_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerHeightsirational_exists_chart_aa5e2e546c8a
