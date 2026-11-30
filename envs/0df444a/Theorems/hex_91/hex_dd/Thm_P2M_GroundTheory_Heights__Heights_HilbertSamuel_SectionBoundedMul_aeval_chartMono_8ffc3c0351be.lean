-- Prove2me | Theorems.hex_91.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_aeval_chartMono_8ffc3c0351be
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_aeval_chartMono_8ffc3c0351be
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:11:45.889643+00:00
-- url     : https://prove2.me/theorems/91dd3d70-073e-593e-a5d0-ef6cc532af2f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul aeval chart Mono 8ffc3c0351be: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul aeval chart Mono 8ffc3c0351
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul aeval chart Mono 8ffc3c0351be construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul aeval chart Mono 8ffc3c0351be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L78-L80

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBoundedMul
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_aeval_chartMono_8ffc3c0351be (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (d : K → ℕ) :
    aeval y (chartMono c d) = ∏ k, y ⟨k, c k⟩ ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBoundedMul».«aeval_chartMono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_aeval_chartMono_8ffc3c0351be
