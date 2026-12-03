-- Prove2me | Theorems.hex_82.hex_63.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_normSq_eval_b0fe4f855d2f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_normSq_eval_b0fe4f855d2f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:15:11.167844+00:00
-- url     : https://prove2.me/theorems/8263c71b-bce4-5570-bbb8-c684ee6a48b6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff norm Sq eval b0fe4f855d2f: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff norm Sq eval b0fe4f855d2f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff norm Sq eval b0fe4f855d2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L90-L93

import Mathlib
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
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
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_normSq_eval_b0fe4f855d2f (P : MvPolynomial J ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : J → ℂ => ‖eval y P‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«contDiff_normSq_eval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_normSq_eval_b0fe4f855d2f
