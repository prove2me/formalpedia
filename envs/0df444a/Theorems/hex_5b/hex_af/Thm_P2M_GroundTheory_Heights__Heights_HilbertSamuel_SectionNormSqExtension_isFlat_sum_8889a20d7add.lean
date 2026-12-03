-- Prove2me | Theorems.hex_5b.hex_af.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_isFlat_sum_8889a20d7add
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_isFlat_sum_8889a20d7add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:15:09.351159+00:00
-- url     : https://prove2.me/theorems/5bafa3e3-86f0-59bc-a518-95d93b60bc6e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension is Flat sum 8889a20d7add: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension is Flat sum 8889a20d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension is Flat sum 8889a20d7add construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension is Flat sum 8889a20d7add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L164-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L164-L171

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_isFlat_sum_8889a20d7add {ι' : Type} (s : Finset ι') {u : ι' → (J → ℂ) → ℝ} {z w : J → ℂ}
    (h : ∀ i ∈ s, IsFlat (u i) z w) : IsFlat (fun x => ∑ i ∈ s, u i x) z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«isFlat_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_isFlat_sum_8889a20d7add
