-- Prove2me | Theorems.hex_a3.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_prod_X_ne_zero_71b2974ef96e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_prod_X_ne_zero_71b2974ef96e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:21.618421+00:00
-- url     : https://prove2.me/theorems/a3db4b30-e4ca-563b-8d5a-1cbf8d875ded
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section prod X ne zero 71b2974ef96e: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section prod X ne zero 71
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section prod X ne zero 71b2974ef96e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section prod X ne zero 71b2974ef96e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L434-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L434-L435

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_prod_X_ne_zero_71b2974ef96e (c : ∀ k, ι k) (e : K → ℕ) : (∏ k, (X ⟨k, c k⟩ : MRingOver ℚ ι) ^ e k) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«prod_X_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_prod_X_ne_zero_71b2974ef96e
