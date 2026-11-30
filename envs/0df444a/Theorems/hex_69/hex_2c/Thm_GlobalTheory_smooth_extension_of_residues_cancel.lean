-- Prove2me | Theorems.hex_69.hex_2c.Thm_GlobalTheory_smooth_extension_of_residues_cancel
-- name    : GlobalTheory.smooth_extension_of_residues_cancel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:37.469849+00:00
-- url     : https://prove2.me/theorems/692cc45d-695b-4f36-b126-3b711a47aa56
-- title:
--   Global Theory: smooth extension of residues cancel
-- statement:
--   The Global Theory construction uses the smooth extension of residues cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueSumHyperplaneZero.lean#L128-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueSumHyperplaneZero.lean#L128-L192

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_7c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousVanishingHyperplaneExtendStatement
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplanesFactorStatement
import Definitions.hex_9e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory

theorem GlobalTheory.smooth_extension_of_residues_cancel :
    ∀ {k : ℕ} {J K : Type} [DecidableEq K] (s : Finset J) (m : J → Finset K) (v : J → K → A0 k) (g : J → A0 k → ℂ),
  (∀ j ∈ s, ContDiff ℝ ∞ (g j)) → (∀ j ∈ s, ∀ a ∈ m j, v j a ≠ 0) →
  (∀ j ∈ s, ∀ a ∈ m j, ∀ a' ∈ m j, a ≠ a' → ∀ r : ℝ, v j a' ≠ r • v j a) →
  (∀ b : A0 k, b ≠ 0 → ∀ x : A0 k, ⟪x, b⟫_ℝ = 0 → (∀ j ∈ s, ∀ a ∈ m j, (∀ r : ℝ, v j a ≠ r • b) → ⟪x, v j a⟫_ℝ ≠ 0) →
    ∑ j ∈ s, ∑ a ∈ (m j).filter (fun a => ∃ r : ℝ, v j a = r • b),
      g j x * ((⟪v j a, b⟫_ℝ : ℂ)⁻¹ * ∏ a' ∈ (m j).erase a, (⟪x, v j a'⟫_ℝ : ℂ)⁻¹) = 0) →
  ∃ F : A0 k → ℂ, ContDiff ℝ ∞ F ∧ ∀ x, (∀ j ∈ s, ∀ a ∈ m j, ⟪x, v j a⟫_ℝ ≠ 0) →
    F x = ∑ j ∈ s, g j x * ∏ a ∈ m j, (⟪x, v j a⟫_ℝ : ℂ)⁻¹ := by sorry
