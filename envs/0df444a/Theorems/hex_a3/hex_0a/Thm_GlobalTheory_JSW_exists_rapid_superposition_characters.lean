-- Prove2me | Theorems.hex_a3.hex_0a.Thm_GlobalTheory_JSW_exists_rapid_superposition_characters
-- name    : GlobalTheory.JSW.exists_rapid_superposition_characters
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:43:50.165571+00:00
-- url     : https://prove2.me/theorems/a30ab6a8-26f6-56da-b36a-d446481768c0
-- title:
--   JSW: exists rapid superposition characters
-- statement:
--   The JSW construction uses the exists rapid superposition characters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRapidSuperpositionCharacters.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRapidSuperpositionCharacters.lean#L9-L34

import Mathlib
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_15.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSuperposition
import Definitions.hex_15.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRapidSuperpositionCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.exists_rapid_superposition_characters :
    ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (Φ : Z → ℂ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ → ∃ (X : Type) (_ : MeasurableSpace X) (ν : Measure X) (_ : SFinite ν) (κ : X → ℂ) (τ : X → Z →L[ℝ] ℝ), Measurable κ ∧ (∀ z, Measurable fun x => τ x z) ∧ (∀ N : ℕ, Integrable (fun x => ‖κ x‖ * (1 + ‖τ x‖) ^ N) ν) ∧ ∀ z, Φ z = ∫ x, κ x * (𝐞 (τ x z) : ℂ) ∂ν := by sorry
