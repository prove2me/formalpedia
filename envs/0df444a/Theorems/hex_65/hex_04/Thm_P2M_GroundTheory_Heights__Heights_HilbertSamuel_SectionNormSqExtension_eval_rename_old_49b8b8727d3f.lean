-- Prove2me | Theorems.hex_65.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eval_rename_old_49b8b8727d3f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eval_rename_old_49b8b8727d3f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:15:09.980532+00:00
-- url     : https://prove2.me/theorems/6504078f-895b-5493-acd9-053da5480a86
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension eval rename old 49b8b8727d3f: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension eval rename old
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension eval rename old 49b8b8727d3f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension eval rename old 49b8b8727d3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L199-L202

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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eval_rename_old_49b8b8727d3f {N : ℕ} (F : MRing ι) (z : (Σ k, addIdx ι N k) → ℂ) :
    eval z (map (Int.castRingHom ℂ) (rename (oldEmb ι N) F)) = eval (basePart₂ z) (map (Int.castRingHom ℂ) F) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«eval_rename_old» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eval_rename_old_49b8b8727d3f
