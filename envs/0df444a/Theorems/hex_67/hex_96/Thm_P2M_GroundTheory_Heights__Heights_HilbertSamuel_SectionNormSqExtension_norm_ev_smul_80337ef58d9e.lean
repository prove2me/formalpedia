-- Prove2me | Theorems.hex_67.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_norm_ev_smul_80337ef58d9e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_norm_ev_smul_80337ef58d9e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:10.431927+00:00
-- url     : https://prove2.me/theorems/6796f29f-750f-5bfe-a7ff-491eff800f34
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension norm ev smul 80337ef58d9e: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension norm ev smul 80337e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension norm ev smul 80337ef58d9e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension norm ev smul 80337ef58d9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L158-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L158-L163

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_norm_ev_smul_80337ef58d9e {F : MRing ι} {a : K → ℕ} (hF : IsMultiHomog F a) (c : K → ℂ) (x : (Σ k, ι k) → ℂ) :
    ‖ev F (fun p => c p.1 * x p)‖ ^ 2 = (∏ k, ‖c k‖ ^ (2 * a k)) * ‖ev F x‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«norm_ev_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_norm_ev_smul_80337ef58d9e
