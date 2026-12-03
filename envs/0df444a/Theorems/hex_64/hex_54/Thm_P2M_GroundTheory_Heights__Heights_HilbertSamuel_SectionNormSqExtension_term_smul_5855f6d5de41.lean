-- Prove2me | Theorems.hex_64.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_term_smul_5855f6d5de41
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_term_smul_5855f6d5de41
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:07.595809+00:00
-- url     : https://prove2.me/theorems/6454022b-31b0-5ffc-a20a-d7544ae81b6c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension term smul 5855f6d5de41: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension term smul 5855f6d5de41
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension term smul 5855f6d5de41 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension term smul 5855f6d5de41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L187-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L187-L200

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_term_smul_5855f6d5de41 {F : MRing ι} {a b : K → ℕ} (hF : IsMultiHomog F a) (t : K → ℤ)
    (hab : ∀ k, (a k : ℤ) = b k + t k) {c : K → ℂ} (hc : ∀ k, c k ≠ 0) (x : (Σ k, ι k) → ℂ) :
    ‖ev F (fun p => c p.1 * x p)‖ ^ 2 / Nd b (fun p => c p.1 * x p) =
      wt c (fun k => 2 * t k) * (‖ev F x‖ ^ 2 / Nd b x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«term_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_term_smul_5855f6d5de41
