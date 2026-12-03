-- Prove2me | Theorems.hex_a1.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eq_zero_of_tangent_5c53403a2a70
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eq_zero_of_tangent_5c53403a2a70
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:15:11.10443+00:00
-- url     : https://prove2.me/theorems/a1d9a7cb-d3a7-5149-b3f1-49b7809df9f3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv eq zero of tangent 5c53403a2a70: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv eq zero of tangent 5c53403a2a70 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv eq zero of tangent 5c53403a2a70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L84-L88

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eq_zero_of_tangent_5c53403a2a70 {I : Ideal (MvPolynomial J ℤ)} {z w : J → ℂ}
    (h : IsConeTangent (Int.castRingHom ℂ) I z w) {f : MvPolynomial J ℤ} (hf : f ∈ I) :
    fderiv ℂ (fun y => eval y (map (Int.castRingHom ℂ) f)) z w = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«fderiv_eq_zero_of_tangent» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eq_zero_of_tangent_5c53403a2a70
