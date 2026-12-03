-- Prove2me | Theorems.hex_83.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffAt_of_on_ed580d899cad
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffAt_of_on_ed580d899cad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:42:29.141564+00:00
-- url     : https://prove2.me/theorems/8353f9a2-e68d-5cdc-8586-c001a66f45af
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff At of on ed580d899cad: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff At
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff At of on ed580d899cad construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension cont Diff At of on ed580d899cad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L106-L108

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffAt_of_on_ed580d899cad {f : ((Σ k, ι k) → ℂ) → ℝ} (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (blockNZ ι))
    {x : (Σ k, ι k) → ℂ} (hx : x ∈ blockNZ ι) : ContDiffAt ℝ 2 f x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«contDiffAt_of_on» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffAt_of_on_ed580d899cad
