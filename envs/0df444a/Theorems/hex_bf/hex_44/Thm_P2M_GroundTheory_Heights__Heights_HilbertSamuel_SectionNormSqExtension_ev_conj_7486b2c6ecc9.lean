-- Prove2me | Theorems.hex_bf.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_ev_conj_7486b2c6ecc9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_ev_conj_7486b2c6ecc9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:10.723283+00:00
-- url     : https://prove2.me/theorems/bf44b0fd-8f26-5dfb-8a80-a3f5497a5c3e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension ev conj 7486b2c6ecc9: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension ev conj 7486b2c6ecc9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension ev conj 7486b2c6ecc9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension ev conj 7486b2c6ecc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L245-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L245-L249

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_ev_conj_7486b2c6ecc9 (F : MRing ι) (x : (Σ k, ι k) → ℂ) :
    ev F (fun p => starRingEnd ℂ (x p)) = starRingEnd ℂ (ev F x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«ev_conj» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_ev_conj_7486b2c6ecc9
