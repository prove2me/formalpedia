-- Prove2me | Theorems.hex_6d.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_exists_measurable_lift_735aa3158600
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_exists_measurable_lift_735aa3158600
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:13:19.094051+00:00
-- url     : https://prove2.me/theorems/6d96eadb-f55c-4018-8563-fe0c9e1241d1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure exists measurable lift 735aa3158600: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure exists measurable lif
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure exists measurable lift 735aa3158600 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure exists measurable lift 735aa3158600 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L142-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L142-L168

import Mathlib
import Definitions.hex_fb.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMeasure
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_13.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPrimeZariskiDense
import Definitions.hex_7b.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMeasure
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMeasure
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_exists_measurable_lift_735aa3158600 (R : AnRes P J e) [MeasurableSpace R.X] [BorelSpace R.X] :
    ∃ φ : R.X → (Σ k, ι k) → ℂ, Measurable φ ∧ ∀ x, ∃ x₀, x ∈ R.U x₀ ∧ φ x = R.lift x₀ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMeasure».«exists_measurable_lift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_exists_measurable_lift_735aa3158600
