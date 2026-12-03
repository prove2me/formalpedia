-- Prove2me | Theorems.hex_b8.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_analyticAt_eval_8accfd5c1d4e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_analyticAt_eval_8accfd5c1d4e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:15:11.007134+00:00
-- url     : https://prove2.me/theorems/b85a95a3-ea95-5217-943c-8ef798e8f5da
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension analytic At eval 8accfd5c1d4e: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension analytic At eva
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension analytic At eval 8accfd5c1d4e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension analytic At eval 8accfd5c1d4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L72-L82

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_analyticAt_eval_8accfd5c1d4e (P : MvPolynomial J ℂ) (z : J → ℂ) : AnalyticAt ℂ (fun y => eval y P) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«analyticAt_eval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_analyticAt_eval_8accfd5c1d4e
