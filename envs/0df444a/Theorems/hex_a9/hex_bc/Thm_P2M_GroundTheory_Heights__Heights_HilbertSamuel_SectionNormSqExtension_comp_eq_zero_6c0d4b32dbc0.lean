-- Prove2me | Theorems.hex_a9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_comp_eq_zero_6c0d4b32dbc0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_comp_eq_zero_6c0d4b32dbc0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:31.686155+00:00
-- url     : https://prove2.me/theorems/a9bc4738-c0f4-5921-a61e-43947a2515d9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension comp eq zero 6c0d4b32dbc0: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension comp eq zero 6c0d4b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension comp eq zero 6c0d4b32dbc0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension comp eq zero 6c0d4b32dbc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/ExistsFormOfMemChartRingZ.lean#L396-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/ExistsFormOfMemChartRingZ.lean#L396-L400

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_comp_eq_zero_6c0d4b32dbc0 {g : MRing ι} {δ : K → ℕ} (hδ : δ ∉ g.support.image _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension.blockDeg) : comp g δ = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«comp_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_comp_eq_zero_6c0d4b32dbc0
