-- Prove2me | Theorems.hex_48.hex_ca.Thm_GlobalTheory_exists_integral_idempotent_of_not_dvd_discr
-- name    : GlobalTheory.exists_integral_idempotent_of_not_dvd_discr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:46.584048+00:00
-- url     : https://prove2.me/theorems/48caaf91-d145-5b17-8115-1c25eb5d48c4
-- title:
--   Global Theory: exists integral idempotent of not dvd discr
-- statement:
--   The Global Theory construction uses the exists integral idempotent of not dvd discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombination.lean#L70-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEmbeddingsSeparatingCombination.lean#L70-L113

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.exists_integral_idempotent_of_not_dvd_discr :
    ∀ (E : Type) [Field E] [NumberField E] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (p : ℕ), p.Prime → ‖(p : C)‖ < 1 → ¬ p ∣ (NumberField.discr E).natAbs → ∀ σ : E →+* C, ∃ (n : ℕ) (a : Fin n → 𝓞 E) (c : Fin n → C), (∀ j, ‖c j‖ ≤ 1) ∧ ∑ j, c j * σ (a j : E) = 1 ∧ ∀ φ : E →+* C, φ ≠ σ → ∑ j, c j * φ (a j : E) = 0 := by sorry
