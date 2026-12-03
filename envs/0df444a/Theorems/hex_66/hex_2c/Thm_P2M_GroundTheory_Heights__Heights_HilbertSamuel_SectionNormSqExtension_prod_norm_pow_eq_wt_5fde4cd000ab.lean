-- Prove2me | Theorems.hex_66.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_norm_pow_eq_wt_5fde4cd000ab
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_norm_pow_eq_wt_5fde4cd000ab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:09.414031+00:00
-- url     : https://prove2.me/theorems/662c4403-1dc2-59c2-9917-98ece7bcfdb5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension prod norm pow eq wt 5fde4cd000ab: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension prod norm po
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension prod norm pow eq wt 5fde4cd000ab construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension prod norm pow eq wt 5fde4cd000ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L179-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L179-L185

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_norm_pow_eq_wt_5fde4cd000ab (c : K → ℂ) (a : K → ℕ) :
    (∏ k, ‖c k‖ ^ (2 * a k)) = wt c (fun k => 2 * (a k : ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«prod_norm_pow_eq_wt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_norm_pow_eq_wt_5fde4cd000ab
