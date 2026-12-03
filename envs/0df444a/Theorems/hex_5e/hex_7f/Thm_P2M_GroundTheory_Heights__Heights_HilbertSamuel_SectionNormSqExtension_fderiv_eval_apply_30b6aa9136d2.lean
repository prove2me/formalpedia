-- Prove2me | Theorems.hex_5e.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eval_apply_30b6aa9136d2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eval_apply_30b6aa9136d2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:15:09.588184+00:00
-- url     : https://prove2.me/theorems/5e7f0360-44fd-57c0-8820-fddc4fa94fa6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv eval apply 30b6aa9136d2: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv eval ap
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv eval apply 30b6aa9136d2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv eval apply 30b6aa9136d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L67-L70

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eval_apply_30b6aa9136d2 (P : MvPolynomial J ℂ) (x w : J → ℂ) :
    fderiv ℂ (fun y => eval y P) x w = ∑ q, eval x (pderiv q P) * w q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«fderiv_eval_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eval_apply_30b6aa9136d2
