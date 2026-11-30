-- Prove2me | Theorems.hex_b4.hex_31.Thm_GlobalTheory_exists_subring_pid_localization_coprime
-- name    : GlobalTheory.exists_subring_pid_localization_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:26:35.941858+00:00
-- url     : https://prove2.me/theorems/b4311e2e-975b-4f00-abb0-13741b0a26aa
-- title:
--   Global Theory: exists subring pid localization coprime
-- statement:
--   The Global Theory construction uses the exists subring pid localization coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalizationAwayFromPrime.lean#L6-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalizationAwayFromPrime.lean#L6-L56

import Mathlib
import Definitions.hex_13.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrime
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

theorem GlobalTheory.exists_subring_pid_localization_coprime :
    ∀ (F : Type) [Field F] [NumberField F] (p : ℕ), p.Prime → ∃ R : Subring F, IsPrincipalIdealRing R ∧
    ∀ x : F, x ∈ R ↔ ∃ s : ℕ, s.Coprime p ∧ IsIntegral ℤ ((s : F) * x) := by sorry
