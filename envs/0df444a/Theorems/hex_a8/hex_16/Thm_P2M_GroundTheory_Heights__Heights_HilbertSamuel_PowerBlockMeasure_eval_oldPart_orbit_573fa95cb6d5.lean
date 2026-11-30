-- Prove2me | Theorems.hex_a8.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_oldPart_orbit_573fa95cb6d5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_oldPart_orbit_573fa95cb6d5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:10:02.056136+00:00
-- url     : https://prove2.me/theorems/a81679fb-d899-53f2-9b99-6e3a65550467
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure eval old Part orbit 573fa95cb6d5: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure eval old Part orbit 573f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure eval old Part orbit 573fa95cb6d5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure eval old Part orbit 573fa95cb6d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L106-L111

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_oldPart_orbit_573fa95cb6d5 {g : MvPolynomial (Σ k, ι k) ℂ} {d : K → ℕ} (hg : IsMultiHomog g d)
    {z z' : (Σ k, addIdx ι N k) → ℂ} (h : SameOrbit z z') :
    ∃ u : ℂ, u ≠ 0 ∧ eval (basePart₂ z) g = u * eval (basePart₂ z') g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMeasure».«eval_oldPart_orbit» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_oldPart_orbit_573fa95cb6d5
